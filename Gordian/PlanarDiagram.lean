import ProofWidgets.Component.HtmlDisplay
open Lean ProofWidgets
open scoped ProofWidgets.Jsx

/--
  A crossing is made of 4 strands,
  ordered so the first one is the incoming under-strand,
  and each following strand is counter-clockwise
-/
structure Crossing where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving Repr, BEq, Hashable, ToJson, FromJson

def Crossing.slot (x : Crossing) : Fin 4 → Nat
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | 3 => x.d

structure PlanarDiagram where
  crossings : Array Crossing
  deriving Repr, ToJson, FromJson

structure KnotProps where
  pd: PlanarDiagram
  deriving Server.RpcEncodable

def trefoil : PlanarDiagram := ⟨#[⟨1,5,2,4⟩, ⟨3,1,4,6⟩, ⟨5,3,6,2⟩]⟩

@[widget_module]
def Gordian : Component KnotProps where
  javascript := include_str ".." / ".lake" / "build" / "js" / "gordian.js"

#html jsx%{<Gordian pd={trefoil} />}
