import Gordian.Widget
import Gordian.Certify

-- The Unknot, has no crossings at all
def unknot := PD[]
#gordian unknot

-- This is equivalent to the unknot (under Reidmeister move I)
-- Just to show how crossings work and look like
def monotwist := PD[X[1,1,2,2]]
#gordian monotwist

-- The Trefoil is the simplest non-trivial knot
def trefoil := PD[X[1,5,2,4], X[3,1,4,6], X[5,3,6,2]]
#gordian trefoil

-- The Hopf link is the simplest non-trivial link
def hopf := PD[X[4,1,3,2], X[2,3,1,4]]
#gordian hopf

-- This PD is malformed!
def broken := PD[X[1,1,2,1]]
#gordian broken

-- This PD belongs to a virtual knot, which can't exist in 3D euclidean space
def virtual := PD[X[2,4,3,1], X[3,1,4,2]]
#gordian virtual

-- A famous knot - the Endless Knot, a motif in buddhist art
def endless := PD[X[2,10,3,9], X[4,12,5,11], X[6,14,7,13], X[8,4,9,3], X[10,2,11,1], X[12,8,13,7], X[14,6,1,5]]
#gordian endless

-- A famous link - the Borromean Rings, remove one and the others are untied
def borromean := PD[X[6,1,7,2], X[12,8,9,7], X[4,12,1,11], X[10,5,11,6], X[8,4,5,3], X[2,9,3,10]]
#gordian borromean

-- KnotInfo has knots of up to 13 crossings, this is the last one on their list
def k13n5110 := PD[
  X[7, 1, 8, 26], X[1, 19, 2, 18],
  X[17, 3, 18, 2], X[3, 17, 4, 16],
  X[13, 5, 14, 4], X[5, 13, 6, 12],
  X[19, 7, 20, 6], X[25, 9, 26, 8],
  X[9, 23, 10, 22], X[21, 11, 22, 10],
  X[11, 21, 12, 20], X[14, 23, 15, 24],
  X[24, 15, 25, 16]
]
#gordian k13n5110

/-!
## Colorability proofs
`colorable% e p` and `not_colorable% e p` find a coloring (or a certificate that there is none)
while the file is processed, and leave only checking it to the kernel.
Since p-colorability is a link invariant, diagrams with different answers are different links.
-/

-- Mathlib only knows 2 and 3 to be prime as instances
instance : Fact (Nat.Prime 5) := ⟨by decide⟩
instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The unknot isn't 3-colorable: a diagram without crossings has only constant colorings...
theorem unknot_not_3colorable : ∃ pL, unknot.toPreLink = .ok pL ∧ ¬pL.IsColorable 3 :=
  not_colorable% unknot.toPreLink 3

-- ...and neither is its twisted diagram, as expected of an invariant
theorem monotwist_not_3colorable : ∃ pL, monotwist.toPreLink = .ok pL ∧ ¬pL.IsColorable 3 :=
  not_colorable% monotwist.toPreLink 3

-- The trefoil is 3-colorable
theorem trefoil_3colorable : ∃ pL, trefoil.toPreLink = .ok pL ∧ pL.IsColorable 3 :=
  colorable% trefoil.toPreLink 3

-- The endless knot is both 3- and 5-colorable
theorem endless_3colorable : ∃ pL, endless.toPreLink = .ok pL ∧ pL.IsColorable 3 :=
  colorable% endless.toPreLink 3

theorem endless_5colorable : ∃ pL, endless.toPreLink = .ok pL ∧ pL.IsColorable 5 :=
  colorable% endless.toPreLink 5

-- The Borromean rings aren't 3-colorable
theorem borromean_not_3colorable : ∃ pL, borromean.toPreLink = .ok pL ∧ ¬pL.IsColorable 3 :=
  not_colorable% borromean.toPreLink 3

-- The largest example: 3-colorable, but not 7-colorable
theorem k13n5110_3colorable : ∃ pL, k13n5110.toPreLink = .ok pL ∧ pL.IsColorable 3 :=
  colorable% k13n5110.toPreLink 3

-- This proof takes a few seconds to check, but without the elab certifiers this would take about a minute
theorem k13n5110_not_7colorable : ∃ pL, k13n5110.toPreLink = .ok pL ∧ ¬pL.IsColorable 7 :=
  not_colorable% k13n5110.toPreLink 7
