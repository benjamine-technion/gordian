import Gordian.PlanarDiagram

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
def nonsense := PD[X[1,1,2,1]]
#gordian nonsense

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
