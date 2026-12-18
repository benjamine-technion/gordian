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
def PlanarDiagram.strand (pd : PlanarDiagram k) (dt : Dart k) : Fin (2 * k) :=
  (pd.crossings[dt.1]).slot dt.2

/--
Calculate for every dart the other dart belonging to its strand.
Each entry in the result containts the partner dart of the dart corresponding to the entry's index.
-/
def PlanarDiagram.strands (pd : PlanarDiagram k) :
  Except String (Array (Dart k)) := do
  -- first, find for each strand its darts
  let mut occ : Std.HashMap (Fin (2 * k)) (Array (Dart k)) := {}
  for cross in pd.crossings, ci in List.finRange k do
    for i in List.finRange 4 do
      let strand := cross.slot i
      -- strands are stored 0-based, but reported 1-based to match the PD input
      if strand ≥ 2 * k then
        throw s!"strand label {strand.val + 1} is out of range (expected 1 to {2 * k})"
      occ := occ.insert strand ((occ.getD strand #[]).push (ci, i))
  -- then, check that there are exactly two darts per strand,
  -- and fill each dart index with the correspoding partner dart
  let mut table : Array (Dart k) :=
    Array.ofFn (n := 4 * k) fun j => (⟨j / 4, by omega⟩, ⟨j % 4, by omega⟩)
  for (strand, darts) in occ do
    match darts with
    | #[d₁, d₂] => table := (table.set! d₁.toIdx d₂).set! d₂.toIdx d₁
    | _ => throw s!"strand {strand.val + 1} occurs {darts.size} times (expected 2)"
  return table

structure PDWithStrands (k : Nat) where
  pd : PlanarDiagram k
  strandMap : Array (Dart k)

def PlanarDiagram.prepare (pd : PlanarDiagram k) : Except String (PDWithStrands k) :=
  return { pd, strandMap := ← pd.strands }

/--
Get the next dart of the same face of the knot.
-/
def PDWithStrands.step (P : PDWithStrands k) (dt : (Dart k)) :
  (Dart k) :=
  (P.strandMap.getD dt.toIdx dt).σ

/--
Calculates the faces of the knot, using crossings as vertices and strands as edges.
Each face is defined by the darts traversed to find it.
-/
def PDWithStrands.faces (P : PDWithStrands k) : Array (Array (Dart k)) := Id.run do
  let mut seen : Array Bool := Array.replicate (4 * k) false
  let mut faces := #[]
  for c in List.finRange k do
    for i in List.finRange 4 do
      if seen[c.val * 4 + i.val]! then continue
      let mut face := #[]
      let mut dt : Dart k := (c, i)
      repeat
        seen := seen.set! dt.toIdx true
        face := face.push dt
        dt := P.step dt
        if dt == (c, i) then break
      faces := faces.push face
  return faces

/--
Checks whether the planar diagram does indeed represent a classical knot
embedded in 3D euclidean space (based on Euler's formula).
-/
def PDWithStrands.isPlanar (P : PDWithStrands k) : Bool :=
  P.faces.size = 0 ∨ P.faces.size = P.pd.crossings.size + 2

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
