module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Cases
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# An attempt at the formalization of mathematical knots and links
Originally written by Ashvni Narayanan, modified by Benjamin Eckel
-/

@[expose] public section

/-- Combinatorial darts (half-edges), adapted to a predetermined crossing count k -/
abbrev Dart k := Fin k × Fin 4

/--
Gets the dart of the next strand around the crossing - σ is from sommet, French for vertex.
It is a permutation.
-/
def Dart.σ {k : Nat} : Equiv.Perm (Dart k) where
  toFun dt := (dt.1, dt.2 + 1)
  invFun dt := (dt.1, dt.2 - 1)
  left_inv := by
    rw [Function.LeftInverse]
    simp
  right_inv := by
    rw [Function.RightInverse, Function.LeftInverse]
    simp

structure PreLink (k : Nat) where
  /-- a bijective mapping between darts and strand "sides"
  (k crossings mean 2k strands and 4k darts) -/
  bij : Equiv (Dart k) (Fin (2 * k) × Fin 2)
  /-- a dart belonging to the incoming understrand of a crossing is marked as its "zero" side -/
  zero : ∀ dt : Dart k, dt.2 = 0 → (bij dt).2 = 0
  /-- directionality: connected strands on the same crossing must have different side markers -/
  dir : ∀ dt : Dart k, (bij dt.σ.σ).2 ≠ (bij dt).2

variable {k : Nat} (pL : PreLink k)

def αf (dt : Dart k) : Dart k :=
  pL.bij.symm ((pL.bij dt).1, (pL.bij dt).2 + 1)

lemma αf_invol (dt : Dart k) : αf pL (αf pL dt) = dt := by
  rw [αf, αf]
  simp only [Fin.isValue, Equiv.apply_symm_apply, add_assoc, Fin.reduceAdd,
    add_zero, Prod.mk.eta, Equiv.symm_apply_apply]

/--
Given a dart, returns the other other dart belonging to its strand -
α is from arête, French for edge.
It is an involution, and therefore a permutation.
-/
def α : Equiv.Perm (Dart k) :=
  Function.Involutive.toPerm (αf pL) (αf_invol pL)

/--
Get the next dart of the same face of the knot - φ is for face (both French and English).
It is a permutation, as a composition of permutations.
-/
def φ : Equiv.Perm (Dart k) :=
  Equiv.trans (α pL) Dart.σ

/-- Gives the number of faces of the link, used to deduce planarity of the link diagram. -/
def Face := Quotient (Equiv.Perm.SameCycle.setoid (φ pL))

instance : DecidableRel (Equiv.Perm.SameCycle.setoid (φ pL)).r :=
  inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle (φ pL)))

instance : Fintype (Face pL) := Quotient.fintype _

-- is this necessary? check later.
/-- Darts are adjacent when σ or α joins them. -/
def dartGraph : SimpleGraph (Dart k) where
  Adj d e := d ≠ e ∧ (e = Dart.σ d ∨ d = Dart.σ e ∨ e = α pL d)
  symm := by
    constructor
    rintro d e ⟨hne, hadj⟩
    refine ⟨Ne.symm hne, ?_⟩
    rcases hadj with hσd | hσe | hα
    · exact Or.inr (Or.inl hσd)
    · exact Or.inl hσe
    · refine (Or.inr (Or.inr ?_))
      rw [hα]
      exact (Equiv.symm_apply_eq (α pL)).mp rfl
  loopless := by
    constructor
    rintro d ⟨hne, _⟩
    exact (ne_self_iff_false d).mp hne

/-- A link is a planar prelink, where planarity is defined by Euler's theorem. -/
structure Link (k : Nat) where
  prelink : PreLink k
  isPlanar : k = 0 ∨ Fintype.card (Face prelink) = k + 2
  -- dartGraph: dartGraph prelink
