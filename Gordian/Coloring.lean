module

public import Gordian.Link
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Fox p-Colorings for Knots and Links
Written by Benjamin Eckel
-/

@[expose] public section

/--
Uses Gaussian Elimination to transform an m × n matrix (as a nested vector) over ZMod p to its RREF form.

Also returns the pivot columns, in increasing order:
their count is the rank, and the remaining columns are the free ones.
-/
def RREF {m : Nat} {n : Nat} {p : Nat} [Fact p.Prime]
  (A : Vector (Vector (ZMod p) n) m) : Vector (Vector (ZMod p) n) m × Array (Fin n) := Id.run do
  let mut r : Nat := 0
  let mut B := A
  let mut pivots : Array (Fin n) := #[]
  for c in List.finRange n do
    if r == m then break
    for i in List.finRange m do
      if i < r then continue
      let pivot := (B.get i).get c
      if pivot != 0 then
        -- a pivot has been found: normalize its row and swap with row r
        let pivotRow := (B.get i).map (· * pivot⁻¹)
        B := (B.swapIfInBounds i r).setIfInBounds r pivotRow
        -- then eliminate all other rows
        for j in List.finRange m do
          if j == r then continue
          let target := (B.get j).get c
          if target == 0 then continue
          B := B.modify j (fun row => Vector.zipWith (fun x y => x - target * y) row pivotRow)
        pivots := pivots.push c
        r := r + 1
        break
  return (B, pivots)

/-- The strand a dart belongs to. -/
def PreLink.strand {k : Nat} (pL : PreLink k) (d : Dart k) : Fin (2 * k) := (pL.bij d).1

/--
Helper function that modifies a vector over ZMod p based on strand data.
-/
def PreLink.addAtDart {k : Nat} {p : Nat}
    (pL : PreLink k) (d : Dart k) (coeff : ZMod p) (row : Vector (ZMod p) (2 * k)) :
    Vector (ZMod p) (2 * k) :=
  row.modify (pL.strand d) (· + coeff)

/--
Generates the Fox p-coloring matrix for a given prelink.
-/
def PreLink.colorMatrix {k : Nat} (p : Nat) (pL : PreLink k) :
    Vector (Vector (ZMod p) (2 * k)) (2 * k) :=
  let zeros : Vector (ZMod p) (2 * k) := Vector.replicate (2 * k) 0
  Vector.ofFn fun i =>
    -- for the first k rows we'll set up the over-strand equality: x_b - x_d = 0
    if hlow : i.val < k then
      let d : Dart k := (⟨i, hlow⟩, 1)
      zeros |> pL.addAtDart d 1 |> pL.addAtDart d.σ.σ (-1)
    -- and for the last k we'll set the colorability condition: 2x_b - x_a - x_c = 0
    else
      have := i.isLt
      let d : Dart k := (⟨i - k, by omega⟩, 0)
      zeros |> pL.addAtDart d (-1) |> pL.addAtDart d.σ.σ (-1) |> pL.addAtDart d.σ 2

/--
The p-Colorability Proposition - Given a prelink, whether it has a p-coloring that:
- Satisfies the coloring rule for every crossing,
- And does not use only one color.
-/
def PreLink.IsColorable {k : Nat} (pL : PreLink k) (p : Nat) : Prop :=
  ∃ clr : Fin (2 * k) → ZMod p,
    (∀ c : Fin k,
      let x (i : Fin 4) := clr (pL.strand (c, i))
      x 1 = x 3 ∧ 2 * x 1 = x 0 + x 2)
    ∧ ¬Function.IsConst clr

/--
Given an RREF matrix A with its pivot columns, and a free column f,
extracts the basis vector of the solution space of Ax = 0 belonging to f:
x_f = 1, every other free variable is 0, and each pivot variable is read off its row.
-/
def solveZero {m : Nat} {n : Nat} {p : Nat}
    (A : Vector (Vector (ZMod p) n) m) (pivots : Array (Fin n)) (f : Fin n) :
    Vector (ZMod p) n := Id.run do
  let mut x : Vector (ZMod p) n := (Vector.replicate n 0).set f 1
  -- in RREF, the r-th row has its leading 1 at column pivots[r], so walking both together
  -- pairs each pivot column with its row, whose equation reads x_c + A[r][f] * x_f = 0
  for c in pivots, row in A.toArray do
    x := x.set c (-(row.get f))
  return x

/--
The free (non-pivot) columns of an RREF matrix, given its pivot columns.
-/
def freeCols {n : Nat} (pivots : Array (Fin n)) : Array (Fin n) :=
  (Array.finRange n).filter (!pivots.contains ·)

/--
A basis for the solution space of Ax = 0, given A in RREF with its pivot columns.
-/
def nullBasis {m : Nat} {n : Nat} {p : Nat}
    (A : Vector (Vector (ZMod p) n) m) (pivots : Array (Fin n)) : Array (Vector (ZMod p) n) :=
  (freeCols pivots).map (solveZero A pivots)

/--
Checks whether a coloring fulfills the requirements.
-/
def PreLink.colorChecker {k : Nat} {p : Nat} (pL : PreLink k) (clr : Fin (2 * k) → ZMod p) : Bool :=
  decide ((∀ c : Fin k,
      let x (i : Fin 4) := clr (pL.strand (c, i))
      x 1 = x 3 ∧ 2 * x 1 = x 0 + x 2)
    ∧ ¬∀ i j, clr i = clr j)

/--
A soundness proof for the color checker.
-/
theorem PreLink.colorChecker_sound {k : Nat} {p : Nat}
  (pL : PreLink k) (clr : Fin (2 * k) → ZMod p) (h : pL.colorChecker clr = true) :
  pL.IsColorable p := by
  refine ⟨clr, ?_⟩
  constructor <;> simp only [PreLink.colorChecker, decide_eq_true_eq] at h
  · simp only [Fin.isValue]
    obtain ⟨ha, _⟩ := h
    exact ha
  · simp only [Function.IsConst]
    obtain ⟨_, hb⟩ := h
    exact hb

/--
Tries to calculate an explicit p-coloring for the given prelink.
-/
def PreLink.findColoring {k : Nat} (pL : PreLink k) (p : Nat) [Fact p.Prime] :
  Option (Fin (2 * k) → ZMod p) := Id.run do
  let (colorMat, pivots) := RREF (pL.colorMatrix p)
  let results := nullBasis colorMat pivots
  for result in results do
    let coloring := fun i : Fin (2 * k) => result.get i
    if pL.colorChecker coloring then return (Option.some coloring)
  return Option.none

/--
Checks whether the result of `PlanarDiagram.toPreLink` is both a valid prelink and colorable.
-/
def certifyColorable {k : Nat} (e : Except String (PreLink k)) (p : Nat) [Fact p.Prime] : Bool :=
  match e with
  | .ok pL =>
    match pL.findColoring p with
    | some clr => pL.colorChecker clr
    | none => false
  | .error _ => false

/--
A soundness proof for the certifier.
-/
theorem certifyColorable_sound {k : Nat} {e : Except String (PreLink k)} {p : Nat} [Fact p.Prime]
    (h : certifyColorable e p = true) : ∃ pL, e = .ok pL ∧ pL.IsColorable p := by
  unfold certifyColorable at h
  split at h
  · rename_i pL
    split at h
    · rename_i clr _
      exact ⟨pL, rfl, pL.colorChecker_sound clr h⟩
    · contradiction
  · contradiction

/--
Appends an identity matrix to the given matrix, block-wise: `A => [A | I]`
-/
def augment {m : Nat} {n : Nat} {p : Nat} (A : Vector (Vector (ZMod p) n) m) :
  Vector (Vector (ZMod p) (n + m)) m :=
  A.mapFinIdx fun i v h => v.append ((Vector.replicate m 0).set i 1 h)

/--
Converts a matrix in nested vector form into a Mathlib matrix, for stating and proving facts.
-/
def toMatrix {m : Nat} {n : Nat} {p : Nat} (A : Vector (Vector (ZMod p) n) m) :
    Matrix (Fin m) (Fin n) (ZMod p) :=
  Matrix.of fun i j => (A.get i).get j

/--
Tries to find a certificate of non-colorability for the given prelink: a free column f,
and for every other column c, a vector y_c with y_cᵀ · A = e_c - e_f, A being the coloring matrix.
Each such vector shows that x_c = x_f in any solution of Ax = 0, so only constant colorings exist.
Fails if the coloring matrix has more than one free column (that is, the prelink is colorable).
-/
def PreLink.findAntiCertificate {k : Nat} (pL : PreLink k) (p : Nat) [Fact p.Prime] :
    Option (Fin (2 * k) × (Fin (2 * k) → Fin (2 * k) → ZMod p)) := Id.run do
  -- R = RREF([A | I]) = [RREF(A) | E], where E * A = RREF(A)
  let (R, pivots) := RREF (augment (pL.colorMatrix p))
  -- the free columns of A's block: a certificate exists only if there's exactly one
  let free := (List.finRange (2 * k)).filter fun c => !pivots.any (·.val == c.val)
  let [f] := free | return none
  -- the pivot row of each column c of A's block reads e_c - e_f (since constants solve Ax = 0),
  -- and its E block is the y_c that produces it
  let mut ys : Vector (Vector (ZMod p) (2 * k)) (2 * k) :=
    Vector.replicate (2 * k) (Vector.replicate (2 * k) 0)
  for c in pivots, row in R.toArray do
    if h : c.val < 2 * k then
      let y := Vector.ofFn fun j : Fin (2 * k) => row.get ⟨2 * k + j, by have := j.isLt; omega⟩
      ys := ys.set c.val y h
  return some (f, fun c j => (ys.get c).get j)

/--
`PreLink.colorChecker`'s complement: checks a certificate of non-colorability,
as produced by `PreLink.findAntiCertificate`, against the prelink's own coloring matrix.
-/
def PreLink.antiColorChecker {k : Nat} {p : Nat} (pL : PreLink k)
    (f : Fin (2 * k)) (ys : Fin (2 * k) → Fin (2 * k) → ZMod p) : Bool :=
  let A := toMatrix (pL.colorMatrix p)
  decide (∀ c, c ≠ f → ∀ j,
    Matrix.vecMul (ys c) A j = (if j = c then 1 else 0) - (if j = f then 1 else 0))

variable {k : Nat} {p : Nat}

lemma addAtDart_correct
  (pL : PreLink k) (d : Dart k) (coeff : ZMod p) (row : Vector (ZMod p) (2 * k)) :
  ∀ j : Fin (2 * k), (pL.addAtDart d coeff row)[j] = row[j] + (if pL.strand d = j then coeff else 0) := by
    intro j
    unfold PreLink.addAtDart
    simp only [Fin.getElem_fin, Vector.getElem_modify, Fin.val_inj]
    split <;> simp

lemma PreLink.colorMatrix_over_entry (pL : PreLink k) (c : Fin k) (j : Fin (2 * k)) :
  toMatrix (pL.colorMatrix p) ⟨c, by omega⟩ j =
    (if pL.strand (c, 1) = j then 1 else 0) + (if pL.strand (c, 3) = j then -1 else 0) := by
      change (pL.colorMatrix p)[c][j] = _
      unfold PreLink.colorMatrix
      dsimp only
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.is_lt, ↓reduceDIte, Fin.eta]
      rw [← Fin.getElem_fin]
      simp only [addAtDart_correct]
      simp only [Fin.getElem_fin, Vector.getElem_replicate, Fin.isValue, zero_add, add_right_inj]
      exact ite_cond_congr rfl

lemma PreLink.colorMatrix_rule_entry (pL : PreLink k) (c : Fin k) (j : Fin (2 * k)) :
  toMatrix (pL.colorMatrix p) ⟨k + c, by omega⟩ j =
    (if pL.strand (c, 0) = j then -1 else 0) + (if pL.strand (c, 2) = j then -1 else 0)
      + (if pL.strand (c, 1) = j then 2 else 0) := by
      change (pL.colorMatrix p)[k + c][j] = _
      unfold PreLink.colorMatrix
      dsimp only
      simp only [Fin.getElem_fin, Vector.getElem_ofFn, add_lt_iff_neg_left, not_lt_zero,
      ↓reduceDIte, add_tsub_cancel_left, Fin.eta, Fin.isValue]
      rw [← Fin.getElem_fin]
      simp only [addAtDart_correct]
      simp only [Fin.getElem_fin, Vector.getElem_replicate, Fin.isValue, zero_add]
      exact (add_left_inj (if pL.strand (Dart.σ (c, 0)) = j then 2 else 0)).mpr rfl

lemma sum_indicator_mul {n : Nat} (s : Fin n) (a : ZMod p) (x : Fin n → ZMod p) :
  ∑ j, (if s = j then a else 0) * x j = a * x s := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma PreLink.colorMatrix_mulVec_over (pL : PreLink k) (c : Fin k) (clr : Fin (2 * k) → ZMod p) :
  Matrix.mulVec (toMatrix (pL.colorMatrix p)) clr ⟨c, by omega⟩ =
    clr (pL.strand (c, 1)) - clr (pL.strand (c, 3)) := by
    unfold Matrix.mulVec dotProduct
    simp only [Fin.isValue, PreLink.colorMatrix_over_entry]
    simp [add_mul, Finset.sum_add_distrib, ite_mul, sub_eq_add_neg]

lemma PreLink.colorMatrix_mulVec_rule (pL : PreLink k) (c : Fin k) (clr : Fin (2 * k) → ZMod p) :
  Matrix.mulVec (toMatrix (pL.colorMatrix p)) clr ⟨k + c, by omega⟩ =
    2 * clr (pL.strand (c, 1)) - clr (pL.strand (c, 0)) - clr (pL.strand (c, 2)) := by
    unfold Matrix.mulVec dotProduct
    simp only [Fin.isValue, PreLink.colorMatrix_rule_entry]
    simp [add_mul, Finset.sum_add_distrib, ite_mul, sub_eq_add_neg]
    ring

/--
Any coloring (constant or not) is a solution to Ax = 0, where A is the prelink's color matrix.
-/
lemma PreLink.colorMatrix_mulVec_eq_zero (pL : PreLink k) (clr : Fin (2 * k) → ZMod p)
  (h : ∀ c : Fin k,
    let x (i : Fin 4) := clr (pL.strand (c, i))
    x 1 = x 3 ∧ 2 * x 1 = x 0 + x 2) :
  Matrix.mulVec (toMatrix (pL.colorMatrix p)) clr = 0 := by
  funext ⟨i, hi⟩
  rw [Pi.zero_apply]
  by_cases hlow : i < k
  · rw [pL.colorMatrix_mulVec_over ⟨i, hlow⟩ clr]
    have hc := h ⟨i, hlow⟩
    dsimp only at hc
    rw [hc.1, sub_self]
  · obtain ⟨c, rfl⟩ : ∃ c : Fin k, i = k + c := ⟨⟨i - k, by omega⟩, by simp only; omega⟩
    rw [pL.colorMatrix_mulVec_rule c clr]
    have hc := h c
    dsimp only at hc
    rw [hc.2]
    ring

/--
The anti-checker's soundness proof - if it returns true, the prelink is indeed not p-colorable.
-/
theorem PreLink.antiColorChecker_sound
  (pL : PreLink k) (f : Fin (2 * k)) (ys : Fin (2 * k) → Fin (2 * k) → ZMod p)
  (h : pL.antiColorChecker f ys = true) :
  ¬pL.IsColorable p := by
  by_contra hcontra
  obtain ⟨clr, hclr, hnonconst⟩ := hcontra
  have hzero := PreLink.colorMatrix_mulVec_eq_zero pL clr hclr
  simp only [PreLink.antiColorChecker, decide_eq_true_eq] at h
  have hclr_eq : ∀ c, clr c = clr f := by
    intro c
    by_cases hcf : c = f
    · rw [hcf]
    · have hys : dotProduct (ys c) (Matrix.mulVec (toMatrix (colorMatrix p pL)) clr) = 0 := by rw [hzero, dotProduct_zero]
      rw [Matrix.dotProduct_mulVec, show Matrix.vecMul (ys c) (toMatrix (colorMatrix p pL)) = _ from funext (h c hcf)] at hys
      simp only [dotProduct, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hys
      exact sub_eq_zero.mp hys
  exact hnonconst fun i j => (hclr_eq i).trans (hclr_eq j).symm

/--
A prelink without crossings' only coloring is (vacuously) constant.
-/
lemma PreLink.not_isColorable_of_k_eq_zero (pL : PreLink k) (p : Nat) (hk : k = 0) :
    ¬pL.IsColorable p := by
  subst k
  by_contra hcontra
  unfold PreLink.IsColorable at hcontra
  obtain ⟨_, _, hnonconst⟩ := hcontra
  exact hnonconst fun i => i.elim0

/--
Wrapping certifier, as in the positive case.
Prelinks without crossings have no certificate (there's no free column), and are handled separately.
-/
def certifyNotColorable (e : Except String (PreLink k)) (p : Nat) [Fact p.Prime] : Bool :=
  match e with
  | .ok pL =>
    if k = 0 then true else
    match pL.findAntiCertificate p with
    | some (f, ys) => pL.antiColorChecker f ys
    | none => false
  | .error _ => false

/--
The wrapper's soundness proof.
-/
theorem certifyNotColorable_sound {k : Nat} {e : Except String (PreLink k)} {p : Nat} [Fact p.Prime]
  (h : certifyNotColorable e p = true) : ∃ pL, e = .ok pL ∧ ¬pL.IsColorable p := by
  unfold certifyNotColorable at h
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
