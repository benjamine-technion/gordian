import Gordian.Coloring

/-!
# Elaboration-time Certificates
Searching for a certificate inside the kernel (as `decide +kernel` does when the search is part
of the decided statement) is slow. Instead, the elaborators here run the search as ordinary
compiled code while the file is processed, and insert the result as a literal term.
The kernel then only has to check that literal, so the search itself is never trusted.
Written by Benjamin Eckel
-/

open Lean Elab Term Meta

/--
Elaborates `search` as a term of type α, runs it as compiled code,
and returns its value written out as a literal term.
-/
unsafe def evalAsLiteral (α : Type) [ToExpr α] (search : Term) : TermElabM Expr := do
  let type := toTypeExpr α
  let e ← elabTermEnsuringType search type
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  return toExpr (← evalExpr α type e)

/-! ## The positive side -/

/--
A p-coloring as plain data, for the result of a conversion such as `PlanarDiagram.toPreLink`:
a color per strand, as numbers. None if the conversion failed or there is no coloring.
-/
def coloringData {k : Nat} (e : Except String (PreLink k)) (p : Nat) [Fact p.Prime] :
    Option (List Nat) :=
  match e with
  | .ok pL => (pL.findColoring p).map fun clr => (List.finRange (2 * k)).map fun s => (clr s).val
  | .error _ => none

/--
Turns coloring data (as produced by `coloringData`) back into a coloring.
Missing entries are read as 0.
-/
def decodeColoring {k : Nat} {p : Nat} (data : List Nat) : Fin (2 * k) → ZMod p :=
  fun s => ((data.getD s 0 : Nat) : ZMod p)

/--
Checks that the result of a conversion such as `PlanarDiagram.toPreLink` is a valid prelink,
and that the given coloring (as plain data) is a p-coloring of it.
The coloring is searched for outside the kernel (see `coloring%`).
-/
def certifyColorableWith {k : Nat} (e : Except String (PreLink k)) (p : Nat)
    (data : Option (List Nat)) : Bool :=
  match e with
  | .ok pL =>
    match data with
    | some d => pL.colorChecker (decodeColoring (k := k) (p := p) d)
    | none => false
  | .error _ => false

/--
Soundness of `certifyColorableWith`: whatever the coloring data,
if the check succeeds, the conversion produced a prelink, and it is p-colorable.
-/
theorem certifyColorableWith_sound {k : Nat} {e : Except String (PreLink k)} {p : Nat}
    {data : Option (List Nat)} (h : certifyColorableWith e p data = true) :
    ∃ pL, e = .ok pL ∧ pL.IsColorable p := by
  unfold certifyColorableWith at h
  split at h
  · rename_i pL
    split at h
    · rename_i d
      exact ⟨pL, rfl, pL.colorChecker_sound _ h⟩
    · contradiction
  · contradiction

/--
`coloring% e p` computes `coloringData e p` while elaborating,
and becomes the resulting value, written out as a literal.
-/
syntax (name := coloringLit) "coloring% " term:max ppSpace term:max : term

@[term_elab coloringLit]
unsafe def elabColoring : TermElab := fun stx _ => do
  match stx with
  | `(coloring% $e $p) => evalAsLiteral (Option (List Nat)) (← `(coloringData $e $p))
  | _ => throwUnsupportedSyntax

/--
`colorable% e p` proves `∃ pL, e = .ok pL ∧ pL.IsColorable p`, where `e` is the result of a
conversion such as `PlanarDiagram.toPreLink`: the coloring is computed while elaborating,
and only its check is left to the kernel.
-/
macro "colorable% " e:term:max ppSpace p:term:max : term =>
  `(certifyColorableWith_sound (data := coloring% $e $p) (by decide +kernel))

/-! ## The negative side -/

/--
A certificate of non-p-colorability as plain data, for the result of a conversion such as
`PlanarDiagram.toPreLink`: the free column, and for every column c the vector y_c, as numbers.
None if the conversion failed or there is no certificate.
-/
def antiCertData {k : Nat} (e : Except String (PreLink k)) (p : Nat) [Fact p.Prime] :
    Option (Nat × List (List Nat)) :=
  match e with
  | .ok pL => (pL.findAntiCertificate p).map fun (f, ys) =>
      (f.val, (List.finRange (2 * k)).map fun c =>
        (List.finRange (2 * k)).map fun j => (ys c j).val)
  | .error _ => none

/--
Turns certificate data (as produced by `antiCertData`) back into a free column and vectors y_c.
Fails if the free column is out of range; missing entries of the vectors are read as 0.
-/
def decodeAntiCert {k : Nat} {p : Nat} (data : Nat × List (List Nat)) :
    Option (Fin (2 * k) × (Fin (2 * k) → Fin (2 * k) → ZMod p)) :=
  if h : data.1 < 2 * k then
    some (⟨data.1, h⟩, fun c j => (((data.2.getD c []).getD j 0 : Nat) : ZMod p))
  else none

/--
Checks that the result of a conversion such as `PlanarDiagram.toPreLink` is a valid prelink,
and that the given certificate (as plain data) shows it isn't p-colorable.
Prelinks without crossings have no certificate (there's no free column), and are handled separately.
The certificate is searched for outside the kernel (see `anti_certificate%`).
-/
def certifyNotColorableWith {k : Nat} (e : Except String (PreLink k)) (p : Nat)
    (data : Option (Nat × List (List Nat))) : Bool :=
  match e with
  | .ok pL =>
    if k = 0 then true else
    match data.bind (decodeAntiCert (k := k) (p := p)) with
    | some (f, ys) => pL.antiColorChecker f ys
    | none => false
  | .error _ => false

/--
Soundness of `certifyNotColorableWith`: whatever the certificate data,
if the check succeeds, the conversion produced a prelink, and it isn't p-colorable.
-/
theorem certifyNotColorableWith_sound {k : Nat} {e : Except String (PreLink k)} {p : Nat}
    {data : Option (Nat × List (List Nat))} (h : certifyNotColorableWith e p data = true) :
    ∃ pL, e = .ok pL ∧ ¬pL.IsColorable p := by
  unfold certifyNotColorableWith at h
  split at h
  · rename_i pL
    split at h
    · rename_i hk
      exact ⟨pL, rfl, pL.not_isColorable_of_k_eq_zero p hk⟩
    · split at h
      · rename_i f ys _
        exact ⟨pL, rfl, pL.antiColorChecker_sound f ys h⟩
      · contradiction
  · contradiction

/--
`anti_certificate% e p` computes `antiCertData e p` while elaborating,
and becomes the resulting value, written out as a literal.
-/
syntax (name := antiCertificate) "anti_certificate% " term:max ppSpace term:max : term

@[term_elab antiCertificate]
unsafe def elabAntiCertificate : TermElab := fun stx _ => do
  match stx with
  | `(anti_certificate% $e $p) =>
    evalAsLiteral (Option (Nat × List (List Nat))) (← `(antiCertData $e $p))
  | _ => throwUnsupportedSyntax

/--
`not_colorable% e p` proves `∃ pL, e = .ok pL ∧ ¬pL.IsColorable p`, where `e` is the result of a
conversion such as `PlanarDiagram.toPreLink`: the certificate is computed while elaborating,
and only its check is left to the kernel.
-/
macro "not_colorable% " e:term:max ppSpace p:term:max : term =>
  `(certifyNotColorableWith_sound (data := anti_certificate% $e $p) (by decide +kernel))
