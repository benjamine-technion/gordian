import ProofWidgets.Component.HtmlDisplay
import Gordian.PlanarDiagram
import Gordian.Coloring
open Lean ProofWidgets
open scoped ProofWidgets.Jsx

structure AuxGraph where
  vnum : Nat
  adjList : Array (Array Nat)
  outer : Array Nat -- vertices of the outer face, Tutte embedding will pin to a regular polygon
  paths : Array (Array Nat) -- vertices forming the paths of each link component in the drawing
  deriving Repr, ToJson, FromJson

/--
Triangulates the planar diagram's graph, in preparation for Tutte embedding and drawing.
In particular:
- Every dart, strand midpoint and face center gets a new vertex.
- Darts are connected to their original vertex, to eachother in a 4-cycle, and to their strand's midpoint.
- Faces are connected to all their darts and strand midpoints.
-/
def PreLink.calcAuxGraph {k : Nat} (pL : PreLink k) : AuxGraph := Id.run do
  let vnum := 8 * k + 1
  let faces := pL.faces
  /-
  crossings will be vertices 0 to n-1
  darts will then be vertices n to 5n-1 (4n verts)
  then we'll add the midpoints, vertices 5n to 7n-1 (2n verts)
  and finally the faces, vertices 7n to 8n (n + 1 verts, since the outer face won't have a vertice)
  -/
  let dartToVert (dt: Dart k) : Nat := k + dt.toIdx
  let strandToVert (s: Nat) : Nat := (5 * k) + s
  let faceToVert (f: Nat) : Nat := (7 * k) + f
  let mut adjList: Array (Array Nat) := Array.replicate vnum #[]
  -- maps each dart to the strand midpoint it connects to, we'll need this later
  let mut midMap : Array Nat := Array.replicate (4 * k) 0
  for cross in List.finRange k do
    for i in List.finRange 4 do
      let dt : Dart k := (cross, i)
      let dtIdx : Nat := dt.toIdx
      -- crossing-to-dart
      adjList := adjList.modify cross (·.push (dartToVert dt))
      adjList := adjList.modify (dartToVert dt) (·.push cross)
      -- dart-to-dart (these edges form "wheels" around each crossing)
      adjList := adjList.modify (dartToVert dt) (·.push (dartToVert (dt.σ)))
      adjList := adjList.modify (dartToVert (dt.σ)) (·.push (dartToVert dt))
      -- dart-to-midpoint
      let strand := strandToVert (pL.bij dt).1
      midMap := midMap.set! dtIdx strand
      adjList := adjList.modify strand (·.push (dartToVert dt))
      adjList := adjList.modify (dartToVert dt) (·.push strand)
  let mut outer : Array Nat := #[]
  let outerIdx := (List.range faces.size).foldl
    (fun best f => if faces[f]!.size > faces[best]!.size then f else best) 0
  for face in faces, fi in List.range faces.size do
    for dt in face do
      let arc := #[dartToVert dt, midMap[dt.toIdx]!, dartToVert (pL.α dt)]
      if fi == outerIdx then
        -- setting up the outer face
        outer := outer ++ arc
      else
        -- face-to-dart and face-to-midpoint (making sure indices are continuous)
        let fv := faceToVert fi - (if fi > outerIdx then 1 else 0)
        adjList := adjList.modify fv (·.append arc)
        for av in arc do
          adjList := adjList.modify av (·.push fv)
  -- and finally, the paths, starting from the first dart and walking through crossings
  -- same logic as in PreLink.faces, to enable travelling along all components of a link
  let mut seen := Array.replicate (4 * k) false
  let mut paths : Array (Array Nat) := #[]
  for c in List.finRange k do
    for i in List.finRange 4 do
      let start : Dart k := (c, i)
      if seen[start.toIdx]! then continue
      let mut path := #[]
      let mut dt := start
      repeat
        seen := (seen.set! dt.toIdx true).set! dt.σ.σ.toIdx true
        path := path.append #[midMap[dt.toIdx]!, dartToVert dt, dt.1, dartToVert dt.σ.σ]
        dt := pL.α dt.σ.σ
        if dt == start then break
      paths := paths.push path
  return { vnum, adjList, outer, paths }

/--
A 3-coloring of the prelink's strands, as a color (0, 1 or 2) per strand, if one exists.
-/
def PreLink.threeColoring {k : Nat} (pL : PreLink k) : Option (Array Nat) :=
  (pL.findColoring 3).map fun clr => (Array.finRange (2 * k)).map fun s => (clr s).val

structure KnotProps where
  graph : AuxGraph
  /-- a color per strand, or none if the link isn't 3-colorable -/
  coloring : Option (Array Nat)
  deriving Server.RpcEncodable

@[widget_module]
def Gordian : Component KnotProps where
  javascript := include_str ".." / ".lake" / "build" / "js" / "gordian.js"

def pdToHtml {k : Nat} (pd : PlanarDiagram k) : ProofWidgets.Html :=
  match pd.toLink with
  | .ok l    => if l.isPlanar
                then jsx%{<Gordian graph={l.prelink.calcAuxGraph} coloring={l.prelink.threeColoring} />}
                else jsx%{
                      <div>
                        <h2 style={json% {color: "#ff5555"}}>Classical knots/links only!</h2>
                        The knot/link represented by this planar diagram is impossible in 3D euclidean space.
                      </div>
                    }
  | .error e => jsx%{
    <div>
      <h2 style={json% {color: "#ff5555"}}>Not a knot! (not a link either)</h2>
      Please make sure your planar diagram is well-formed. Reason: {.text e}
    </div>
  }

macro "#gordian " t:term : command => `(#html pdToHtml $t)
