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

/--
  A Planar Diagram (PD) is a representation of a knot using its crossings.
-/
structure PlanarDiagram where
  crossings : Array Crossing

/--
  Get the strand a dart belongs to.
-/
def PlanarDiagram.strand (pd: PlanarDiagram) (dt: Dart) : Nat :=
  (pd.crossings[dt.1]!).slot dt.2

/--
  Calculate for every dart the other dart belonging to its strand - α is from arête, French for edge.
  Each entry in the result containts the partner dart of the dart corresponding to the entry's index.
-/
def PlanarDiagram.α (pd: PlanarDiagram) : Except String (Array Dart) := do
  -- first, find for each strand its darts
  let mut occ : Std.HashMap Nat (Array Dart) := {}
  for cross in pd.crossings, ci in List.range pd.crossings.size do
    for i in List.finRange 4 do
      let strand := cross.slot i
      occ := occ.insert strand ((occ.getD strand #[]).push (ci, i))
  -- then, check that there are exactly two darts per strand, and fill each dart index with the correspoding α dart
  let mut table : Array Dart := Array.replicate (4 * pd.crossings.size) (0, 0)
  for (strand, darts) in occ do
    match darts with
    | #[d₁, d₂] => table := (table.set! d₁.toIdx d₂).set! d₂.toIdx d₁
    | _ => throw s!"strand {strand} occurs {darts.size} times (expected 2)"
  return table

/--
  Finds for each crossing the strands that enter over it.
  This is enough information (with the PD itself) to know for every crossing which strands are over and which are under.
-/
def PlanarDiagram.weave (pd: PlanarDiagram) : Array Nat := Id.run do
  let n := pd.crossings.size
  return pd.crossings.map (fun cross =>
    if cross.b = 2 * n ∨ cross.d = 2 * n
      then 2 * n
      else (min cross.b cross.d)
  )

structure PDWithAlpha where
  pd: PlanarDiagram
  alphaMap: Array Dart

def PlanarDiagram.prepare (pd : PlanarDiagram) : Except String PDWithAlpha :=
  return { pd, alphaMap := ← pd.α }

/--
  Get the next dart of the same face of the knot - φ is for face (both French and English).
-/
def PDWithAlpha.φ (P: PDWithAlpha) (dt: Dart) : Dart := (P.alphaMap[dt.toIdx]!).σ

/--
  Calculates the faces of the knot, using crossings as vertices and strands as edges.
  Each face is defined by the darts traversed to find it.
-/
def PDWithAlpha.faces (P: PDWithAlpha) : Array (Array Dart) := Id.run do
  let n := P.pd.crossings.size
  let mut seen : Array Bool := Array.replicate (4 * n) false
  let mut faces := #[]

  for c in List.range n do
    for i in List.finRange 4 do
      if seen[c * 4 + i]! then continue
      let mut face := #[]
      let mut dt : Dart := (c, i)

      repeat
        seen := seen.set! dt.toIdx true
        face := face.push dt
        dt := P.φ dt
        if dt == (c, i) then break
      faces := faces.push face
  return faces

/--
  Checks whether the planar diagram does indeed represent a classical knot embedded in 3D euclidean space (based on Euler's formula).
-/
def PDWithAlpha.isPlanar (P: PDWithAlpha) : Bool := P.faces.size = 0 ∨ P.faces.size = P.pd.crossings.size + 2

structure AuxGraph where
  vnum : Nat
  adjList: Array (Array Nat)
  outer : Array Nat -- vertices of the outer face, which Tutte embedding will pin to a regular polygon
  path: Array Nat -- vertices forming the path of the knot drawing, in order
  deriving Repr, ToJson, FromJson

/--
  Triangulates the planar diagram's graph, in preparation for Tutte embedding and drawing.
  In particular:
  - Every dart, strand midpoint and face center gets a new vertex.
  - Darts are connected to their original vertex, to eachother in a 4-cycle, and to their strand's midpoint.
  - Faces are connected to all their darts and strand midpoints.
-/
def PDWithAlpha.calcAuxGraph (P: PDWithAlpha) (faces: Array (Array Dart)) : AuxGraph := Id.run do
  let n := P.pd.crossings.size -- crossings will be vertices 0 to n-1
  let vnum := 8 * n + 1
  let dartToVert (dt: Dart) : Nat := n + dt.toIdx -- darts will then be vertices n to 5n-1 (4n verts)
  let strandToVert (s: Nat) : Nat := (5 * n) + (s - 1) -- then we'll add the midpoints, vertices 5n to 7n-1 (2n verts, s - 1 because strands start at 1)
  let faceToVert (f: Nat) : Nat := (7 * n) + f -- and finally the faces, vertices 7n to 8n (n + 1 verts, since the outer face will not have a vertice)

  let mut adjList: Array (Array Nat) := Array.replicate vnum #[]
  let mut midMap : Array Nat := Array.replicate (4 * n) 0 -- maps each dart to the strand midpoint it connects to, we'll need this later

  for cross in List.range n do
    for i in List.finRange 4 do
      let dt : Dart := (cross, i)
      let dtIdx : Nat := dt.toIdx

      -- crossing-to-dart
      adjList := adjList.modify cross (·.push (dartToVert dt))
      adjList := adjList.modify (dartToVert dt) (·.push cross)

      -- dart-to-dart (these edges form "wheels" around each crossing)
      adjList := adjList.modify (dartToVert dt) (·.push (dartToVert (dt.σ)))
      adjList := adjList.modify (dartToVert (dt.σ)) (·.push (dartToVert dt))

      -- dart-to-midpoint
      let strand := strandToVert (P.pd.strand dt)
      midMap := midMap.set! dtIdx strand
      adjList := adjList.modify strand (·.push (dartToVert dt))
      adjList := adjList.modify (dartToVert dt) (·.push strand)

  let mut outer : Array Nat := #[]
  let outerIdx := (List.range faces.size).foldl
    (fun best f => if faces[f]!.size > faces[best]!.size then f else best) 0

  for face in faces, fi in List.range faces.size do
    for dt in face do
      let arc := #[dartToVert dt, midMap[dt.toIdx]!, dartToVert (P.alphaMap[dt.toIdx]!)]
      if fi == outerIdx then
        -- setting up the outer face
        outer := outer ++ arc
      else
        -- face-to-dart and face-to-midpoint (making sure indices are continuous)
        let fv := faceToVert fi - (if fi > outerIdx then 1 else 0)
        adjList := adjList.modify fv (·.append arc)
        for av in arc do
          adjList := adjList.modify av (·.push fv)

  -- and finally, the path, starting from the first dart and walking through crossings
  let mut path := #[]
  let mut dt : Dart := (0, 0)
  if n > 0 then repeat
    path := path.append #[midMap[dt.toIdx]!, dartToVert dt, dt.1, dartToVert dt.σ.σ]
    dt := P.alphaMap[dt.σ.σ.toIdx]!
    if dt = (0, 0) then break

  return { vnum, adjList, outer, path }

-- Resyntaxing of PD instantiations, matching Mathematica's Style
syntax "X[" term "," term "," term "," term "]" : term
macro_rules
  | `(X[$a, $b, $c, $d]) => `(Crossing.mk $a $b $c $d)

syntax "PD[" term,* "]" : term
macro_rules
  | `(PD[$xs,*]) => `(PlanarDiagram.mk #[$xs,*])

-- The simplest non-trivial knot, the Trefoil
def trefoil := PD[X[1,5,2,4], X[3,1,4,6], X[5,3,6,2]]
def monotwist := PD[X[1,1,2,2]]
def unknot := PD[]

structure KnotProps where
  graph: AuxGraph
  weave: Array Nat
  deriving Server.RpcEncodable

@[widget_module]
def Gordian : Component KnotProps where
  javascript := include_str ".." / ".lake" / "build" / "js" / "gordian.js"

def pdToHtml (pd: PlanarDiagram) : ProofWidgets.Html :=
  match pd.prepare with
  | .ok P    => if P.isPlanar
                then jsx%{<Gordian graph={P.calcAuxGraph P.faces} weave={P.pd.weave}/>}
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

macro "#knot " t:term : command => `(#html pdToHtml $t)

#knot unknot
#knot monotwist
#knot trefoil
