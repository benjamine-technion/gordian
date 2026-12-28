module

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

/-- Whether the dart passes over the crossing it's in. -/
def Dart.IsOver {k : Nat} (dt : Dart k) : Prop := dt.2 = 1 ∨ dt.2 = 3

/--
Gets the dart of the next strand around the crossing - σ is from sommet, French for vertex.
It is a permutation.
-/
def Dart.σ {k : Nat} : Equiv.Perm (Dart k) where
  toFun dt := (dt.1, dt.2 + 1)
  invFun dt := (dt.1, dt.2 + 3)
  left_inv := by
    rw [Function.LeftInverse]
    simp
    omega
  right_inv := by
    rw [Function.RightInverse, Function.LeftInverse]
    simp
    omega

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
def PreLink.α : Equiv.Perm (Dart k) :=
  Function.Involutive.toPerm (αf pL) (αf_invol pL)

/--
Get the next dart of the same face of the knot - φ is for face (both French and English).
It is a permutation, as a composition of permutations.
-/
def PreLink.φ : Equiv.Perm (Dart k) :=
  Equiv.trans pL.α Dart.σ

/-- Gives the number of faces of the link, used to deduce planarity of the link diagram. -/
def Face := Quotient (Equiv.Perm.SameCycle.setoid (pL.φ))

instance : DecidableRel (Equiv.Perm.SameCycle.setoid (pL.φ)).r :=
  inferInstanceAs (DecidableRel (Equiv.Perm.SameCycle (pL.φ)))

instance : Fintype (Face pL) := Quotient.fintype _

instance : DecidableEq (Face pL) := inferInstanceAs (DecidableEq (Quotient _))

def Face.mk (pL : PreLink k) (d : Dart k) : Face pL := Quotient.mk _ d

theorem Face.mk_eq_iff (pL : PreLink k) (a b : Dart k) :
    Face.mk pL a = Face.mk pL b ↔ pL.φ.SameCycle a b :=
    Quotient.eq

@[simp] theorem Face.mk_φ (pL : PreLink k) (d : Dart k) :
    Face.mk pL (pL.φ d) = Face.mk pL d := by
    rw [Face.mk_eq_iff, Equiv.Perm.sameCycle_apply_left]

@[elab_as_elim] theorem Face.ind {pL : PreLink k} {motive : Face pL → Prop}
    (h : ∀ d, motive (Face.mk pL d)) (f : Face pL) : motive f := by
    induction f using Quotient.ind
    apply h

theorem Face.exists_rep {pL : PreLink k} (f : Face pL) : ∃ d, Face.mk pL d = f :=
  Quot.exists_rep f

/--
A prelink is planar when its face count satisfies Euler's formula
(V - E + F = 2, with k crossings and 2k strands, gives k + 2 faces).
-/
def PreLink.IsPlanar : Prop := k = 0 ∨ Fintype.card (Face pL) = k + 2

instance : Decidable pL.IsPlanar :=
  inferInstanceAs (Decidable (k = 0 ∨ Fintype.card (Face pL) = k + 2))

/-- A link is a prelink, together with a flag telling whether it is planar. -/
structure Link (k : Nat) where
  prelink : PreLink k
  isPlanar : Bool
  isPlanar_iff : isPlanar ↔ prelink.IsPlanar

/-- Wraps a prelink into a link, deciding its planarity. -/
def PreLink.toLink : Link k where
  prelink := pL
  isPlanar := decide pL.IsPlanar
  isPlanar_iff := decide_eq_true_iff

/-- Whether a strand borders a given face. -/
def PreLink.Borders (f : Face pL) (s : Fin (2 * k)) : Prop :=
  f = Face.mk pL (pL.bij.symm (s, 0)) ∨ f = Face.mk pL (pL.bij.symm (s, 1))

instance (f : Face pL) (s : Fin (2 * k)) : Decidable (pL.Borders f s) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Whether the face the given dart is on is a triangle capable of undergoing R-move 3. -/
def PreLink.IsR3Tri (d : Dart k) : Prop :=
  let d₁ := pL.φ d
  let d₂ := pL.φ d₁
  (pL.φ.cycleOf d).support.card = 3
  ∧ d.1 ≠ d₁.1 ∧ d₁.1 ≠ d₂.1 ∧ d.1 ≠ d₂.1
  ∧ ∃ e ∈ [d, d₁, d₂], e.IsOver ∧ (pL.α e).IsOver

instance (d : Dart k) : Decidable d.IsOver :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (d : Dart k) : Decidable (pL.IsR3Tri d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Whether two prelinks are isomorphic through the given relabelings. -/
def PreLink.IsoVia (pL pL' : PreLink k)
  (cp : Equiv.Perm (Fin k)) (sp : Equiv.Perm (Fin (2 * k))) : Prop :=
  ∀ d : Dart k, pL'.bij (cp d.1, d.2) = (sp (pL.bij d).1, (pL.bij d).2)

instance (pL pL' : PreLink k) (cp : Equiv.Perm (Fin k)) (sp : Equiv.Perm (Fin (2 * k))) :
  Decidable (pL.IsoVia pL' cp sp) :=
  inferInstanceAs (Decidable (∀ _ : Dart k, _))

/-- Whether two prelinks are isomorphic through any relabeling. -/
def PreLink.Iso (pL pL' : PreLink k) : Prop :=
  ∃ cp sp, IsoVia pL pL' cp sp

/-- Preforms Reidemeister move 1, creating a loop in a lone strand. -/
def PreLink.twist (pL : PreLink k) (s : Fin (2 * k)) (cw over : Bool) : PreLink (k + 1) :=
  {
    bij := sorry
    zero := sorry
    dir := sorry
  }

/-- Preforms Reidemeister move 2, moving one strand over another. -/
def PreLink.poke (pL : PreLink k) (f : Face pL) (s₁ s₂ : Fin (2 * k))
  (hs₁ : pL.Borders f s₁) (hs₂ : pL.Borders f s₂) : PreLink (k + 2) :=
  {
    bij := sorry
    zero := sorry
    dir := sorry
  }

/-- Preforms Reidemeister move 3, moving a strand to the other side of a crossing. -/
def PreLink.slide (pL : PreLink k) (d : Dart k) (hd : pL.IsR3Tri d) : PreLink k :=
  {
    bij := sorry
    zero := sorry
    dir := sorry
  }
