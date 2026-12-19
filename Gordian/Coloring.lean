module

public import Gordian.Link
public import Mathlib.LinearAlgebra.Matrix.Defs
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

