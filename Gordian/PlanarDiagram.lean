import Gordian.Link

/-!
# Planar Diagrams as Link Representations
Written by Benjamin Eckel
-/

/--
A crossing is made of 4 strands,
ordered so the first one is the incoming under-strand,
and each following strand is counter-clockwise.
-/
structure Crossing (k : Nat) where
  a : Fin (2 * k)
  b : Fin (2 * k)
  c : Fin (2 * k)
  d : Fin (2 * k)

/--
A Planar Diagram (PD) is a representation of a knot using its crossings.
-/
structure PlanarDiagram (k : Nat) where
  crossings : Vector (Crossing k) k

variable {k : Nat}

def Crossing.slot {k : Nat} (x : Crossing k) : Fin 4 → Fin (2 * k)
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d

def Dart.toIdx {k : Nat} (dt : Dart k) : Nat := 4 * dt.1.val + dt.2.val

/--
Get the strand a dart belongs to.
-/
def PlanarDiagram.strandOf (pd : PlanarDiagram k) (dt : Dart k) : Fin (2 * k) :=
  (pd.crossings.get dt.1).slot dt.2

/--
Calculate for every strand the darts belonging to it, as a lookup vector.
The two darts of each strand are in no particular order: which one is incoming
is decided separately, by `PlanarDiagram.dartTypes`.
-/
def PlanarDiagram.dartsOf (pd : PlanarDiagram k) :
  Except String (Vector (Dart k × Dart k) (2 * k)) := do
  -- find for each strand its darts
  let mut occ : Vector (Array (Dart k)) (2 * k) := Vector.replicate (2 * k) #[]
  for cross in pd.crossings, ci in List.finRange k do
    for i in List.finRange 4 do
      let strand := cross.slot i
      occ := occ.set strand ((occ.getD strand #[]).push (ci, i)) (by omega)
  -- then, check that there are exactly two darts per strand, and fill each entry with them both
  let mut table : Vector (Dart k × Dart k) (2 * k) :=
    Vector.ofFn (fun j => ((⟨j / 2, by omega⟩, ⟨j % 2, by omega⟩), (⟨j / 2, by omega⟩, ⟨j % 2, by omega⟩)))
  for strand in List.finRange (2 * k) do
    let darts := occ[strand]
    match darts with
    | #[d₁, d₂] => table := table.set strand (d₁, d₂)
      -- strands are stored 0-based, but reported 1-based to match the PD input
    | _ => throw s!"strand {strand.val + 1} occurs {darts.size} times (expected 2)"
  return table

/--
For every dart (indexed by `Dart.toIdx`), whether its strand is incoming (0) or outgoing (1)
at its crossing.
-/
def PlanarDiagram.dartTypes (pd : PlanarDiagram k) (pairs : Vector (Dart k × Dart k) (2 * k)) :
    Vector (Fin 2) (4 * k) := Id.run do
  let other (d : Dart k) : Dart k :=
    let p := pairs.get (pd.strandOf d)
    if p.1 == d then p.2 else p.1
  let mut types : Vector (Option (Fin 2)) (4 * k) := Vector.replicate (4 * k) none
  -- walks start from the under-strand entries first, then from whatever darts remain
  let starts : List (Dart k) := (List.finRange k).map (·, (0 : Fin 4)) ++
    (List.finRange k).flatMap fun c => (List.finRange 4).map (c, ·)
  for start in starts do
    if types[start.toIdx]!.isSome then continue
    let mut d : Dart k := start
    for _ in List.range (4 * k) do
      types := (types.set! d.toIdx (some 0)).set! d.σ.σ.toIdx (some 1)
      d := other d.σ.σ
      if d == start then break
  return types.map (·.getD 0)

def PlanarDiagram.toPreLink (pd : PlanarDiagram k) :
  Except String (PreLink k) := do
  let dartLookup ← pd.dartsOf
  let types := pd.dartTypes dartLookup
  -- the forwards side of bij reads off each dart's strand and type...
  let toFun (d : Dart k) : Fin (2 * k) × Fin 2 :=
    (pd.strandOf d, types[d.toIdx]!)
  -- ...while the backwards side picks the strand's dart of the requested type
  let invFun (s : Fin (2 * k) × Fin 2) : Dart k :=
    let dartPair := dartLookup.get s.1
    if types[dartPair.1.toIdx]! = s.2 then dartPair.1 else dartPair.2
  -- fill in all the claims, and if anything fails, throw
  if left_inv : ∀ d, invFun (toFun d) = d then
    if right_inv : ∀ s, toFun (invFun s) = s then
      if zero : ∀ d : Dart k, d.2 = 0 → (toFun d).2 = 0 then
        if dir : ∀ d : Dart k, (toFun d.σ.σ).2 ≠ (toFun d).2 then
          return { bij := ⟨toFun, invFun, left_inv, right_inv⟩, zero, dir }
        else throw "a strand doesn't pass straight through a crossing"
      else throw "an under-strand was entered at the outgoing side of a strand"
    else throw "bijection failure (backwards)"
  else throw "bijection failure (forwards)"

/-- The faces of the prelink, as the cycles of φ, each listed in order. -/
def PreLink.faces (pL : PreLink k) : Array (Array (Dart k)) := Id.run do
  let mut seen := Array.replicate (4 * k) false
  let mut faces := #[]
  for c in List.finRange k do
    for i in List.finRange 4 do
      let start : Dart k := (c, i)
      if seen[start.toIdx]! then continue
      let mut face := #[]
      let mut dt := start
      for _ in List.range (4 * k) do
        seen := seen.set! dt.toIdx true
        face := face.push dt
        dt := pL.φ dt
        if dt == start then break
      faces := faces.push face
  return faces

/-- Builds a link from a planar diagram; its planarity is recorded in `Link.isPlanar`. -/
def PlanarDiagram.toLink (pd : PlanarDiagram k) : Except String (Link k) :=
  PreLink.toLink <$> pd.toPreLink

-- Resyntaxing of PD instantiations, matching Mathematica's Style
-- Strand labels are written 1-based (as in Mathematica/KnotInfo), but stored 0-based
syntax "X[" term "," term "," term "," term "]" : term
macro_rules
  | `(X[$a, $b, $c, $d]) => do
    for t in #[a, b, c, d] do
      if t.raw.isNatLit? == some 0 then
        Lean.Macro.throwErrorAt t "strand labels start at 1"
    `(Crossing.mk ($a - 1) ($b - 1) ($c - 1) ($d - 1))

syntax "PD[" term,* "]" : term
macro_rules
  | `(PD[$xs,*]) => `(PlanarDiagram.mk #v[$xs,*])
