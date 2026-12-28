module

public import Gordian.Link

/-!
# Combinatorial Isotopy of Links through Reidemeister Moves
Written by Benjamin Eckel
-/

/-!
Reidemeister and Briggs showed independently that any two link diagrams belonging to the same link,
up to planar isotopy, can be related by preforming the eponymous Reidemeister Moves (R-Moves for short).
We will take this for granted here, as formalizing it is beyond the scope of this project.
-/

@[expose] public section

inductive RMove : (Σ k, PreLink k) → (Σ k, PreLink k) → Prop where
  -- twist a strand
  | R1 {k : Nat} (pL : PreLink k) (s : Fin (2 * k)) (cw : Bool) (over : Bool) :
    RMove ⟨k, pL⟩ ⟨k + 1, pL.twist s cw over⟩
  -- make one strand pass over another
  | R2 {k : Nat} (pL : PreLink k) (f : Face pL) (s₁ s₂ : Fin (2 * k)) (hs₁ : pL.Borders f s₁) (hs₂ : pL.Borders f s₂) :
    RMove ⟨k, pL⟩ ⟨k + 2, pL.poke f s₁ s₂ hs₁ hs₂⟩
  -- move a strand across a crossing
  | R3 {k : Nat} (pL : PreLink k) (f : Face pL) (hf : pL.IsR3Tri f) :
    RMove ⟨k, pL⟩ ⟨k, pL.slide f hf⟩
  | Rlabel {k : Nat} (pL pL' : PreLink k) (h : pL.Iso pL') : RMove ⟨k, pL⟩ ⟨k, pL'⟩
