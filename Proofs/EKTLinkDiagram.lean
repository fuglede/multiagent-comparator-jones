import Proofs.EKTHopfClasp
import Proofs.SmoothingBlockReduction
import Proofs.BracketPortGraph

/-! Endpoint connections and orientations for the EKT link `LL₂(2)`. -/

namespace Jones.EKT

open DirectedCutComponents ResolutionComponents SmoothingBlockReduction

private abbrev Wire := Nat × Nat

/-- The four ports of a box, labelled clockwise from the north-west corner. -/
private structure Ports where
  nw : Nat
  ne : Nat
  se : Nat
  sw : Nat

private def Ports.shift (d : Nat) (ports : Ports) : Ports :=
  ⟨d+ports.nw,d+ports.ne,d+ports.se,d+ports.sw⟩

private structure DiagramCrossing where
  ports : Ports
  sign : Sign

private structure TangleDiagram where
  size : Nat
  boundary : Ports
  wires : List Wire
  crossings : List DiagramCrossing

private def crossingDiagram : TangleDiagram :=
  let ports : Ports := ⟨0,1,3,2⟩
  ⟨4,ports,[],[⟨ports,.positive⟩]⟩

private def throughDiagram : TangleDiagram := ⟨4,⟨0,1,3,2⟩,[(0,1),(2,3)],[]⟩

private def TangleDiagram.shift (d : Nat) (x : TangleDiagram) : TangleDiagram :=
  ⟨x.size,x.boundary.shift d,x.wires.map fun (p,q) => (d+p,d+q),
    x.crossings.map fun c => ⟨c.ports.shift d,c.sign⟩⟩

private def horizontalDiagram (x y : TangleDiagram) : TangleDiagram :=
  let z := y.shift x.size
  ⟨x.size+y.size,⟨x.boundary.nw,z.boundary.ne,z.boundary.se,x.boundary.sw⟩,
    x.wires ++ z.wires ++ [(x.boundary.ne,z.boundary.nw),(x.boundary.se,z.boundary.sw)],
    x.crossings ++ z.crossings⟩

private def verticalDiagram (x y : TangleDiagram) : TangleDiagram :=
  let z := y.shift x.size
  ⟨x.size+y.size,⟨x.boundary.nw,x.boundary.ne,z.boundary.se,z.boundary.sw⟩,
    x.wires ++ z.wires ++ [(x.boundary.sw,z.boundary.nw),(x.boundary.se,z.boundary.ne)],
    x.crossings ++ z.crossings⟩

private def integerTwistDiagram : Nat → TangleDiagram
  | 0 => throughDiagram
  | 1 => crossingDiagram
  | n+2 => horizontalDiagram (integerTwistDiagram (n+1)) crossingDiagram

private def fiveOneTwoDiagram : TangleDiagram :=
  horizontalDiagram (verticalDiagram (integerTwistDiagram 5) crossingDiagram) (integerTwistDiagram 2)

private def mirrorDiagram (t : TangleDiagram) : TangleDiagram :=
  {t with crossings := t.crossings.map fun c => ⟨c.ports,c.sign.flip⟩}

private def TangleDiagram.strandEdges (t : TangleDiagram) : List Wire :=
  t.wires ++ t.crossings.flatMap fun c => [(c.ports.nw,c.ports.se),(c.ports.sw,c.ports.ne)]

-- Smooth each crossing in the local horizontal or vertical direction.
private def tangleStates : List DiagramCrossing → List (List Wire × Int)
  | [] => [([],0)]
  | c :: tail => (tangleStates tail).flatMap fun (edges,exponent) =>
      let p := c.ports
      [((p.nw,p.ne) :: (p.sw,p.se) :: edges, exponent+c.sign.exponent),
       ((p.nw,p.sw) :: (p.ne,p.se) :: edges, exponent-c.sign.exponent)]

private def vertexOf (p : Nat) : Vertex := (0,p)

private def resolvedComponents (t : TangleDiagram) (edges : List Wire) : List (List Vertex) :=
  let vertices := (List.range t.size).map vertexOf
  ((t.wires ++ edges).map fun (p,q) => (vertexOf p,vertexOf q)).foldl joinComponents
    (vertices.map fun p => [p])

private def boundaryVertices (p : Ports) : List Vertex :=
  [vertexOf p.nw,vertexOf p.ne,vertexOf p.se,vertexOf p.sw]

private def closedParts (t : TangleDiagram) (parts : List (List Vertex)) : Nat :=
  (parts.filter fun part => !(part.any (boundaryVertices t.boundary).contains)).length

private def northwestPart (t : TangleDiagram) (parts : List (List Vertex)) : List Vertex :=
  (parts.find? fun part => part.contains (vertexOf t.boundary.nw)).getD []

private def bracketState (t : TangleDiagram) (acc : BracketVector) (state : List Wire × Int) : BracketVector :=
  let parts := resolvedComponents t state.1
  let loops := SparseLaurent.loopPolynomial (closedParts t parts)
  if (northwestPart t parts).contains (vertexOf t.boundary.ne) then
    ⟨SparseLaurent.addShift acc.through loops state.2 1,acc.capCup⟩
  else ⟨acc.through,SparseLaurent.addShift acc.capCup loops state.2 1⟩

private def diagramBracket (t : TangleDiagram) : BracketVector :=
  (tangleStates t.crossings).foldl (bracketState t) ⟨[],[]⟩

private def validBoundary (t : TangleDiagram) (state : List Wire × Int) : Bool :=
  let parts := resolvedComponents t state.1
  let northwest := northwestPart t parts
  let b := t.boundary
  let other := (parts.find? fun part => part.contains (vertexOf b.se)).getD []
  !(northwest.contains (vertexOf b.se)) &&
    ((northwest.contains (vertexOf b.ne) && other.contains (vertexOf b.sw)) ||
      (northwest.contains (vertexOf b.sw) && other.contains (vertexOf b.ne)))

private theorem diagram_boundary_pairings :
    (tangleStates fiveOneTwoDiagram.crossings).all (validBoundary fiveOneTwoDiagram) = true ∧
    (tangleStates (mirrorDiagram fiveOneTwoDiagram).crossings).all
      (validBoundary (mirrorDiagram fiveOneTwoDiagram)) = true := by
  decide +kernel

/-- The box diagram for `5·1·2` has exactly the bracket vector used in
the Hopf pairing. This checks all 256 local smoothings by their component
partitions, retaining both boundary pairings and all interior circles. -/
theorem fiveOneTwo_diagram_bracket : diagramBracket fiveOneTwoDiagram = tangleFiveOneTwo := by
  apply TL₂.Vector.ext
  · decide +kernel
  · decide +kernel

/-- The mirrored box has the mirrored bracket vector. -/
theorem mirror_fiveOneTwo_diagram_bracket :
    diagramBracket (mirrorDiagram fiveOneTwoDiagram) = mirrorBracket tangleFiveOneTwo := by
  apply TL₂.Vector.ext <;> decide +kernel

/-- Pair the given clasp word with the two fixed, explicitly drawn tangle boxes. -/
def claspDiagramBracket (w : BraidWord 3) : SparseLaurent.Polynomial :=
  claspBracketFor w (diagramBracket fiveOneTwoDiagram) (diagramBracket (mirrorDiagram fiveOneTwoDiagram))

theorem claspDiagramBracket_eq (w : BraidWord 3) :
    claspDiagramBracket w = claspBracketFor w tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) := by
  rw [claspDiagramBracket, fiveOneTwo_diagram_bracket, mirror_fiveOneTwo_diagram_bracket]

/-- The two crossing strands in each tangle box, directed from its western ports,
and the sign for those reference directions. -/
def claspTangleCrossings (height : Nat) : List (Edge × Edge × Sign) :=
  let box (tag : Nat) (diagram : TangleDiagram) : List (Edge × Edge × Sign) :=
    diagram.crossings.map fun c =>
      (((tag,c.ports.nw),(tag,c.ports.se)),((tag,c.ports.sw),(tag,c.ports.ne)),c.sign)
  box (height+1) fiveOneTwoDiagram ++ box (height+2) (mirrorDiagram fiveOneTwoDiagram)

private def attach (tag column height : Nat) (t : TangleDiagram) : List Edge :=
  [((0,column),(tag,t.boundary.nw)),((0,column+1),(tag,t.boundary.sw)),
   ((height,column),(tag,t.boundary.ne)),((height,column+1),(tag,t.boundary.se))]

private def rowsFor (w : BraidWord 3) : List (Fin 3 × Routing) := w.map fun c => (c.index,.crossed)
private def claspRows : List (Fin 3 × Routing) := rowsFor claspWord

/-- The clasp is open at its top and bottom, with the two tangle boxes
joining the left and right cable endpoints. -/
def claspDiagramEdges (w : BraidWord 3) : List Edge :=
  let height := w.length
  let left := height+1
  let right := height+2
  openEdges 0 (rowsFor w) ++ attach left 0 height fiveOneTwoDiagram ++
    attach right 2 height (mirrorDiagram fiveOneTwoDiagram) ++
    fiveOneTwoDiagram.strandEdges.map (fun (p,q) => ((left,p),(left,q))) ++
    (mirrorDiagram fiveOneTwoDiagram).strandEdges.map (fun (p,q) => ((right,p),(right,q)))

def claspDiagramVertices (w : BraidWord 3) : List Vertex :=
  closedVertices 3 w.length ++
    (List.range fiveOneTwoDiagram.size).map (fun p => (w.length+1,p)) ++
    (List.range fiveOneTwoDiagram.size).map (fun p => (w.length+2,p))

/-- Put the clasp and both tangle boxes in the port state sum, using the
same vertices and attachments as the strand diagram. -/
def claspPortDiagram (w : BraidWord 3) : PortBracket.Diagram :=
  let height := w.length
  let left := fiveOneTwoDiagram
  let right := mirrorDiagram left
  let boxWires (tag : Nat) (t : TangleDiagram) :=
    t.wires.map fun (p,q) => ((tag,p),(tag,q))
  let boxCrossings (tag : Nat) (t : TangleDiagram) :=
    t.crossings.map fun c =>
      (⟨(tag,c.ports.nw),(tag,c.ports.sw),(tag,c.ports.ne),(tag,c.ports.se),c.sign⟩ : PortBracket.Crossing)
  ⟨claspDiagramVertices w,
    w.zipIdx.flatMap (fun (c,r) => PortBracket.parallelWires r c.index) ++
      attach (height+1) 0 height left ++ attach (height+2) 2 height right ++
      boxWires (height+1) left ++ boxWires (height+2) right,
    w.zipIdx.map (fun (c,r) => PortBracket.braidCrossing r c) ++
      boxCrossings (height+1) left ++ boxCrossings (height+2) right⟩

def ll₂Edges : List Edge := claspDiagramEdges claspWord

def ll₂Vertices : List Vertex := claspDiagramVertices claspWord

/-- The two tangles and the clasp contain 24 crossings in total. -/
theorem link_crossing_count : claspRows.length + 2*fiveOneTwoDiagram.crossings.length = 24 := by
  decide +kernel

/-- Every wire joins two vertices of the finite diagram. -/
theorem link_edges_valid :
    ll₂Edges.all (fun e => ll₂Vertices.contains e.1 && ll₂Vertices.contains e.2) = true := by
  decide +kernel

/-- The actual closed diagram has two components, before smoothing. -/
theorem ll₂_component_count : graphComponentCount ll₂Vertices ll₂Edges = 2 := by
  decide +kernel

private abbrev Directions := Fin 4 → Bool

private def switchDirections (d : Directions) (i : Fin 3) : Directions := fun j =>
  if j = i.castSucc then d i.succ else if j = i.succ then d i.castSucc else d j

private def orientClasp (d : Directions) : BraidWord 3 → Int × Directions
  | [] => (0,d)
  | c :: tail =>
    let next := orientClasp (switchDirections d c.index) tail
    let sign := if d c.index.castSucc = d c.index.succ then c.sign.exponent else -c.sign.exponent
    (sign+next.1,next.2)

private def initialDirections : Directions := fun j => j.val % 2 == 0

private theorem clasp_orientation_returns :
    ∀ j : Fin 4, (orientClasp initialDirections claspWord).2 j = initialDirections j := by
  decide +kernel

private theorem clasp_writhe : (orientClasp initialDirections claspWord).1 = 0 := by
  decide +kernel

-- A true entry points into the box of the crossing bearing that port.
private def tangleDirections : List Bool :=
  [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, false, true, true, true, true, false, false]

private def intoTangle (p : Nat) : Bool := tangleDirections[p]!

private theorem tangle_orientation_on_edges :
    fiveOneTwoDiagram.strandEdges.all (fun (p,q) => intoTangle p != intoTangle q) = true := by
  decide +kernel

private def tangleDirectionsFit (column : Fin 3) (directions : Directions) (t : TangleDiagram) : Bool :=
  (intoTangle t.boundary.nw == !(initialDirections column.castSucc)) &&
  (intoTangle t.boundary.sw == !(initialDirections column.succ)) &&
  (intoTangle t.boundary.ne == directions column.castSucc) &&
  (intoTangle t.boundary.se == directions column.succ)

private theorem tangle_attachments_oriented :
    tangleDirectionsFit 0 (orientClasp initialDirections claspWord).2 fiveOneTwoDiagram = true ∧
    tangleDirectionsFit 2 (orientClasp initialDirections claspWord).2 (mirrorDiagram fiveOneTwoDiagram) = true := by
  decide +kernel

private def tangleWrithe (t : TangleDiagram) : Int :=
  (t.crossings.map fun c =>
    if intoTangle c.ports.nw = intoTangle c.ports.sw then c.sign.exponent else -c.sign.exponent).sum

/-- For the checked orientation, the clasp has writhe zero, and the
contributions of the two tangle boxes cancel. -/
def ll₂Writhe : Int := (orientClasp initialDirections claspWord).1 +
  tangleWrithe fiveOneTwoDiagram + tangleWrithe (mirrorDiagram fiveOneTwoDiagram)

theorem ll₂_writhe : ll₂Writhe = 0 := by
  decide +kernel

/-- The oriented diagram coefficient uses the same writhe normalization
as the challenge braid coefficient. -/
def ll₂JonesCoefficient (e : Int) : Int :=
  (if ll₂Writhe % 2 = 0 then 1 else -1) * SparseLaurent.coefficient
    (claspBracket (diagramBracket fiveOneTwoDiagram)
      (diagramBracket (mirrorDiagram fiveOneTwoDiagram))) (e+3*ll₂Writhe)

/-- The clasp and tangle calculation gives the two-component unlink's
coefficient at every exponent in the challenge normalization. -/
theorem ll₂_coefficient_eq_twoUnlink (e : Int) :
    ll₂JonesCoefficient e = jonesCoefficient ⟨1,[]⟩ e := by
  have two : componentCount ([] : List (Fin 1 × Routing)) = 2 := by decide +kernel
  simp [ll₂JonesCoefficient, ll₂_writhe, fiveOneTwo_diagram_bracket,
    mirror_fiveOneTwo_diagram_bracket, fiveOneTwo_clasp_bracket,
    SparseLaurent.coefficient_loopPolynomial, jonesCoefficient, bracketStates, two]

end Jones.EKT
