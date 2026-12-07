import Proofs.EKTLinkDiagram

/-! Trace and check a circuit through a clasp diagram with the fixed
EKT tangle boxes. -/

namespace Jones.EKT

open DirectedCutComponents ResolutionComponents

private def nextVertex (edges : List Edge) (previous : Option Vertex) (current : Vertex) : Option Vertex :=
  edges.findSome? fun (a,b) =>
    if a == current && some b != previous then some b
    else if b == current && some a != previous then some a
    else none

private def walkCircuit (edges : List Edge) (previous : Option Vertex) (current : Vertex) : Nat → List Edge
  | 0 => []
  | n+1 => match nextVertex edges previous current with
    | none => []
    | some next => (current,next) :: walkCircuit edges (some current) next n

/-- Trace the oriented circuit starting at the first port of a clasp word. -/
def claspCircuit (w : BraidWord 3) : List Edge :=
  walkCircuit (claspDiagramEdges w) none (0,0) (claspDiagramVertices w).length

private def visits (circuit : List Edge) (vertices : List Vertex) (edges : List Edge) : Bool :=
  let sources := circuit.map Prod.fst
  let targets := circuit.map Prod.snd
  sources.eraseDups.length == sources.length && sources.length == vertices.length &&
    vertices.all sources.contains && targets == (sources.drop 1 ++ sources.take 1) &&
    circuit.all (fun (u,v) => edges.contains (u,v) || edges.contains (v,u))

/-- Check that the circuit visits the whole clasp diagram exactly once. -/
def claspCircuitVisits (w : BraidWord 3) (circuit : List Edge) : Bool :=
  visits circuit (claspDiagramVertices w) (claspDiagramEdges w)

end Jones.EKT
