import ProofWidgets.Component.HtmlDisplay
open Lean ProofWidgets
open scoped ProofWidgets.Jsx

/--
  A crossing is made of 4 strands,
  ordered so the first one is the incoming under-strand,
  and each following strand is counter-clockwise.
-/
structure Crossing where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, BEq, Hashable, ToJson, FromJson, Inhabited

def Crossing.slot (x : Crossing) : Fin 4 → Nat
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d

/--
  A dart is essentially half a strand. A knot of n crossings has 4n darts,
  each indexed by crossing and slot.
  This concept is taken from combinatorial maps.
-/
abbrev Dart := Nat × Fin 4

/--
  Get the dart of the next strand around the crossing - σ is from sommet, French for vertex.
-/
def Dart.σ (dt: Dart) : Dart := (dt.1, dt.2 + 1)

def Dart.toIdx (dt: Dart) : Nat := 4 * dt.1 + dt.2.val

-- ToJson and FromJson for Fin 4, since Lean core doesn't have them
instance : ToJson (Fin 4) := ⟨fun i => toJson i.val⟩
instance : FromJson (Fin 4) := ⟨fun j => do
  let v ← j.getNat?
  if h : v < 4 then pure ⟨v, h⟩ else throw s!"{v} out of range for Fin 4"⟩

/--
  A Planar Diagram (PD) is a representation of a knot using its crossings.
-/
structure PlanarDiagram where
  crossings : Array Crossing
  deriving Repr, ToJson, FromJson, Inhabited

/--
  Get the strand a dart belongs to.
-/
def PlanarDiagram.label (pd: PlanarDiagram) (dt: Dart) : Nat :=
  (pd.crossings[dt.1]!).slot dt.2

/--
  Calculate for every dart the other dart belonging to its strand - α is from arête, French for edge.
  Each entry in the result containts the partner dart of the dart corresponding to the entry's index.
-/
def PlanarDiagram.α (pd: PlanarDiagram) : Except String (Array Dart) := do
  -- first, find for each strand its darts
  let mut occ : Std.HashMap Nat (Array Dart) := {}
  for cross in pd.crossings, cn in [0:pd.crossings.size] do
    for i in List.finRange 4 do
      let strand := cross.slot i
      occ := occ.insert strand ((occ.getD strand #[]).push (cn, i))
  -- then, check that there are exactly two darts per strand, and fill each dart index with the correspoding α dart
  let mut table : Array Dart := Array.replicate (4 * pd.crossings.size) (0, 0)
  for (strand, darts) in occ do
    match darts with
    | #[d₁, d₂] => table := (table.set! d₁.toIdx d₂).set! d₂.toIdx d₁
    | _ => throw s!"strand {strand} occurs {darts.size} times (expected 2)"
  return table

structure PDWithAlpha where
  pd: PlanarDiagram
  alphaMap: Array Dart
  deriving Repr, Inhabited

def PlanarDiagram.prepare (pd : PlanarDiagram) : Except String PDWithAlpha :=
  return { pd, alphaMap := ← pd.α }

/--
  Get the next dart of the same face of the knot - φ is for face (both French and English).
-/
def PDWithAlpha.φ (P: PDWithAlpha) (dt: Dart) : Dart := (P.alphaMap[dt.toIdx]!).σ

/--
  Calculates the faces of the knot, using crossings as vertices and strands as edges.
  Each face is defined by the indices of the strands making it up.
-/
def PDWithAlpha.faces (P: PDWithAlpha) : Array (Array Nat) := Id.run do
  let mut seen : Array Bool := Array.replicate (4 * P.pd.crossings.size) false
  let mut faces := #[]
  for c in [0:P.pd.crossings.size] do
    for i in List.finRange 4 do
      if seen[c * 4 + i]! then continue
      let mut face := #[]
      let mut dt : Dart := (c, i)
      repeat
        seen := seen.set! dt.toIdx true
        face := face.push (P.pd.label dt)
        dt := P.φ dt
        if dt == (c, i) then break
      faces := faces.push face
  return faces

/--
  Checks whether the planar diagram does indeed represent a classical knot embedded in 3D euclidean space (based on Euler's formula).
-/
def PDWithAlpha.isPlanar (P: PDWithAlpha) : Bool := P.faces.size = P.pd.crossings.size + 2

-- The simplest non-trivial knot, the Trefoil
def trefoil : PlanarDiagram := ⟨#[⟨1,5,2,4⟩, ⟨3,1,4,6⟩, ⟨5,3,6,2⟩]⟩

#eval trefoil
def trefoilD : PDWithAlpha :=
  match trefoil.prepare with
  | .ok d    => d
  | .error e => panic! e
#eval trefoilD.faces
#eval trefoilD.isPlanar

structure KnotProps where
  pd: PlanarDiagram
  deriving Server.RpcEncodable

@[widget_module]
def Gordian : Component KnotProps where
  javascript := include_str ".." / ".lake" / "build" / "js" / "gordian.js"

def knotToHtml (pd: PlanarDiagram) : ProofWidgets.Html :=
  match pd.prepare with
  | .ok P    => if P.isPlanar
                then jsx%{<Gordian pd={P.pd} />}
                else jsx%{
                      <div>
                        <h2 style={json% {color: "#ff5555"}}>Classical knots only!</h2>
                        This planar diagram's knot is impossible in 3D euclidean space.
                      </div>
                    }
  | .error e => jsx%{
    <div>
      <h2 style={json% {color: "#ff5555"}}>Not a knot!</h2>
      Please make sure your planar diagram is well-formed. Reason: {.text e}
    </div>
  }

macro "#knot " t:term : command => `(#html knotToHtml $t)

#knot trefoil
