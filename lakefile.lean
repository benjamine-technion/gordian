import Lake
open Lake DSL System

package "gordian" where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩, -- pretty-prints `fun a ↦ b`
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, .ofNat 3⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`linter.style.header, false⟩,
    ⟨`linter.style.longLine, false⟩
  ]

require "leanprover-community" / "proofwidgets" @ git "v0.0.121"
require "leanprover-community" / "mathlib"

def widgetDir : FilePath := "widget"

nonrec def Lake.Package.widgetDir (pkg : Package) : FilePath :=
  pkg.dir / widgetDir

def Lake.Package.runNpmCommand (pkg : Package) (args : Array String) : LogIO Unit :=
  if Platform.isWindows then
    proc {
      cmd := "powershell"
      args := #["-Command", "npm.cmd"] ++ args
      cwd := some pkg.widgetDir
    } (quiet := true)
  else
    proc {
      cmd := "npm"
      args
      cwd := some pkg.widgetDir
    } (quiet := true)

input_file widgetPackageLock where
  path := widgetDir / "package-lock.json"
  text := true

input_file widgetRollupConfig where
  path := widgetDir / "rollup.config.js"
  text := true

input_file widgetTsconfig where
  path := widgetDir / "tsconfig.json"
  text := true

input_dir widgetJsSrcs where
  path := widgetDir / "src"
  text := true

target widgetJsAll pkg : Unit := do
  let srcs ← widgetJsSrcs.fetch
  let rollupConfig ← widgetRollupConfig.fetch
  let tsconfig ← widgetTsconfig.fetch
  let widgetPackageLock ← widgetPackageLock.fetch
  srcs.bindM (sync := true) fun _ =>
  rollupConfig.bindM (sync := true) fun _ =>
  tsconfig.bindM (sync := true) fun _ =>
  widgetPackageLock.mapM fun _ => do
    let depTrace := mixTrace (← getTrace) (.ofHash (.ofHashable false) "isDev")
    let traceFile := pkg.dir / ".lake" / "build" / "js" / "lake.trace"
    buildUnlessUpToDate traceFile depTrace traceFile do
      if let some msg := get_config? errorOnBuild then
        error msg
      pkg.runNpmCommand #["clean-install"]
      pkg.runNpmCommand #["run", "build"]

@[default_target]
lean_lib Gordian where
  needs := #[widgetJsAll]
