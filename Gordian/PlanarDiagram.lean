import ProofWidgets.Component.HtmlDisplay
open Lean ProofWidgets
open scoped ProofWidgets.Jsx

def PlanarDiagram := Array (Nat × Nat × Nat × Nat)
  deriving ToJson, FromJson, Server.RpcEncodable

structure KnotProps where
  pd: PlanarDiagram
  deriving Server.RpcEncodable

def trefoil : PlanarDiagram := #[(1,5,2,4), (3,1,4,6), (5,3,6,2)]

@[widget_module]
def Gordian : Component KnotProps where
  javascript := include_str ".." / ".lake" / "build" / "js" / "gordian.js"

#html jsx%{<Gordian pd={trefoil} />}
