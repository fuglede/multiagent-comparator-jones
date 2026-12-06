import Proofs.EKTClaspLaurentTransfer
import Proofs.EKTLinkDiagram
import Proofs.GaussReidemeisterReduction

/-! A 25-crossing EKT clasp diagram with a checked reduction to the
empty Gauss diagram. -/

namespace Jones.EKT

open SparseLaurent DirectedCutComponents ResolutionComponents GaussReidemeister

/-- A clasp word obtained from the three-block scan by adjacent cancellation. -/
def shortCandidateClaspWord : BraidWord 3 :=
  [⟨1,.positive⟩,⟨0,.positive⟩,⟨2,.positive⟩,⟨1,.negative⟩,⟨1,.negative⟩,
   ⟨1,.negative⟩,⟨0,.positive⟩,⟨1,.positive⟩,⟨2,.positive⟩]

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

def shortCandidateCircuit : List Edge :=
  walkCircuit (claspDiagramEdges shortCandidateClaspWord) none (0,0)
    (claspDiagramVertices shortCandidateClaspWord).length

private def visits (circuit : List Edge) (vertices : List Vertex) (edges : List Edge) : Bool :=
  let sources := circuit.map Prod.fst
  let targets := circuit.map Prod.snd
  sources.eraseDups.length == sources.length && sources.length == vertices.length &&
    vertices.all sources.contains && targets == (sources.drop 1 ++ sources.take 1) &&
    circuit.all (fun (u,v) => edges.contains (u,v) || edges.contains (v,u))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortCandidate_visits : visits shortCandidateCircuit (claspDiagramVertices shortCandidateClaspWord)
    (claspDiagramEdges shortCandidateClaspWord) = true := by
  decide +kernel

private def crossingData (w : BraidWord 3) : List (Edge × Edge × Sign × Bool) :=
  let clasp := w.zipIdx.map fun (c,i) =>
    let j := c.index.val
    (((i,j),(i+1,j+1)),((i,j+1),(i+1,j)),c.sign,c.sign == Sign.negative)
  let boxes := (claspTangleCrossings w.length).map fun (a,b,s) => (a,b,s,s == Sign.positive)
  clasp ++ boxes

private def gaussCode (circuit : List Edge) (crossings : List (Edge × Edge × Sign × Bool)) : Code :=
  let directed := crossings.zipIdx.map fun ((a,b,s,firstOver),i) =>
    let sameDirection := circuit.contains a == circuit.contains b
    let positive := (s == .positive) == sameDirection
    ((a,⟨i,firstOver,positive⟩),(b,⟨i,!firstOver,positive⟩))
  let events := directed.flatMap fun (a,b) => [a,b]
  circuit.filterMap fun e => events.findSome? fun (f,event) =>
    if e == f || (e.2,e.1) == f then some event else none

/-- Read the signed Gauss code of a clasp word along an oriented circuit. -/
def claspGaussCode (w : BraidWord 3) (circuit : List Edge) : Code :=
  gaussCode circuit (crossingData w)

def shortCandidateCode : Code := claspGaussCode shortCandidateClaspWord shortCandidateCircuit

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem shortCandidate_code_valid : shortCandidateCode.length = 50 ∧ wellFormed shortCandidateCode = true := by
  decide +kernel

private def shortReduction : List Move :=
  [.bigon 24 8, .triangle 19 37 30, .triangle 31 38 25, .triangle 24 38 32,
   .triangle 33 38 23, .triangle 22 38 34, .triangle 35 37 20, .curl 23,
   .bigon 2 0, .triangle 4 26 14, .bigon 5 16, .triangle 12 22 2, .bigon 15 4,
   .triangle 1 18 9, .bigon 6 22, .triangle 2 8 22, .bigon 21 13, .triangle 2 18 8,
   .bigon 12 20, .triangle 2 6 16, .bigon 19 11, .triangle 2 12 6, .bigon 10 18,
   .triangle 2 4 10, .curl 3, .bigon 17 9, .bigon 7 14, .curl 1]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem shortCandidate_reduces : Reduces shortCandidateCode [] := by
  apply replay_sound shortReduction
  decide +kernel

def shortCandidateWrithe : Int := (shortCandidateCode.filterMap fun e =>
  if e.over then some (if e.positive then 1 else -1) else none).sum

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem shortCandidate_writhe : shortCandidateWrithe = 3 := by decide +kernel

theorem shortCandidate_jones :
    coefficient (addShift [] (claspDiagramBracket shortCandidateClaspWord)
      (-3*shortCandidateWrithe) (Khovanov.paritySign shortCandidateWrithe)) = oneCoefficient := by
  have raw : claspBracketFast shortCandidateClaspWord tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) =
      [(9,-1)] := by decide +kernel
  have exactCoefficients := claspBracketFast_correct shortCandidateClaspWord tangleFiveOneTwo
    (mirrorBracket tangleFiveOneTwo)
  rw [raw] at exactCoefficients
  rw [shortCandidate_writhe, claspDiagramBracket_eq]
  funext e
  simp only [coefficient_addShift, ← exactCoefficients]
  change coefficient [] e + Khovanov.paritySign 3 * coefficient [(9,-1)] (e - -9) = oneCoefficient e
  have normalized : addShift [] [(9,-1)] (-9) (Khovanov.paritySign 3) = [(0,1)] := by decide +kernel
  rw [← coefficient_addShift, normalized]
  simp [coefficient, oneCoefficient]

end Jones.EKT
