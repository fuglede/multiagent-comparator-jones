import Proofs.EKTHopfClasp
import Proofs.SmoothingBlockReduction
import Proofs.BracketPortGraph
import Proofs.BracketBoundaryComponents
import Proofs.BracketPortSymmetry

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

private def taggedWire (tag : Nat) (e : Wire) : Edge := ((tag,e.1),(tag,e.2))

private def taggedCrossing (tag : Nat) (c : DiagramCrossing) : PortBracket.Crossing :=
  ⟨(tag,c.ports.nw),(tag,c.ports.sw),(tag,c.ports.ne),(tag,c.ports.se),c.sign⟩

-- Smooth each crossing in the local horizontal or vertical direction.
private def tangleStates : List DiagramCrossing → List (List Wire × Int)
  | [] => [([],0)]
  | c :: tail => (tangleStates tail).flatMap fun (edges,exponent) =>
      let p := c.ports
      [((p.nw,p.ne) :: (p.sw,p.se) :: edges, exponent+c.sign.exponent),
       ((p.nw,p.sw) :: (p.ne,p.se) :: edges, exponent-c.sign.exponent)]

private theorem sum_tangleStates_append (states : List (List Wire × Int))
    (f g : List Wire × Int → Int) :
    (states.flatMap (fun s => [f s,g s])).sum = (states.map f).sum + (states.map g).sum := by
  induction states with
  | nil => simp
  | cons s tail ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons,
      List.sum_cons, ih]; omega

private theorem box_stateSum (tag : Nat) (cs : List DiagramCrossing)
    (f : List Edge → Int → Int) : PortBracket.stateSum (cs.map (taggedCrossing tag)) f =
      ((tangleStates cs).map fun (edges,power) => f (edges.map (taggedWire tag)) power).sum := by
  induction cs generalizing f with
  | nil => simp [tangleStates, PortBracket.stateSum]
  | cons c tail ih =>
    simp only [tangleStates, List.map_cons, List.map_nil, PortBracket.stateSum, ih, List.map_flatMap]
    rw [sum_tangleStates_append]
    rfl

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

private def resolvedBox (tag : Nat) (t : TangleDiagram) (s : List Wire × Int) : PortBracket.Diagram :=
  ⟨(List.range t.size).map (fun p => (tag,p)),(t.wires ++ s.1).map (taggedWire tag),[]⟩

private def taggedBoundary (tag : Nat) (t : TangleDiagram) : List Vertex :=
  (boundaryVertices t.boundary).map fun v => (tag,v.2)

private def boxPairWires (tag : Nat) (t : TangleDiagram) (cap : Bool) : List Edge :=
  let a := (tag,t.boundary.nw)
  let b := (tag,t.boundary.ne)
  let c := (tag,t.boundary.se)
  let d := (tag,t.boundary.sw)
  if cap then [(a,a),(a,d),(b,b),(b,c),(c,b),(c,c),(d,a),(d,d)]
  else [(a,a),(a,b),(b,a),(b,b),(c,c),(c,d),(d,c),(d,d)]

private def boxStateCheck (tag : Nat) (t : TangleDiagram) (s : List Wire × Int) : Bool :=
  let d := resolvedBox tag t s
  let boundary := taggedBoundary tag t
  let parts := resolvedComponents t s.1
  let cap := !(northwestPart t parts).contains (vertexOf t.boundary.ne)
  d.checkValid && (d.internalComponents boundary).length == closedParts t parts &&
    decide (d.boundaryWires boundary = boxPairWires tag t cap)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem unitCandidate_left_box_checked :
    (tangleStates fiveOneTwoDiagram.crossings).all (boxStateCheck 16 fiveOneTwoDiagram) = true := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem unitCandidate_right_box_checked :
    (tangleStates (mirrorDiagram fiveOneTwoDiagram).crossings).all
      (boxStateCheck 17 (mirrorDiagram fiveOneTwoDiagram)) = true := by
  decide +kernel

private theorem box_graphComponentCount (tag : Nat) (t : TangleDiagram) (s : List Wire × Int)
    (outside : List Vertex) (exterior : List Edge)
    (sub : taggedBoundary tag t ⊆ (resolvedBox tag t s).vertices)
    (boundaryND : (taggedBoundary tag t).Nodup)
    (disjoint : (outside ++ (resolvedBox tag t s).vertices).Nodup)
    (exteriorValid : PortBracket.validEdges (outside ++ taggedBoundary tag t) exterior = true)
    (checked : boxStateCheck tag t s = true) :
    let parts := resolvedComponents t s.1
    let cap := !(northwestPart t parts).contains (vertexOf t.boundary.ne)
    graphComponentCount (outside ++ (resolvedBox tag t s).vertices) (exterior ++ (resolvedBox tag t s).wires) =
      graphComponentCount (outside ++ taggedBoundary tag t) (exterior ++ boxPairWires tag t cap) +
        closedParts t parts := by
  simp only [boxStateCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checked
  have valid := (resolvedBox tag t s).valid_of_check checked.1.1
  rw [PortBracket.Diagram.graphComponentCount_boundary _ valid
    _ _ sub boundaryND disjoint _ exteriorValid, checked.1.2, checked.2]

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

private def claspFace : List Vertex :=
  (List.range 4).map (fun c => (0,c)) ++ (List.range 4).map (fun c => (15,c))

private def claspInterior : List Vertex :=
  (closedVertices 3 15).filter (fun v => 0 < v.1 && v.1 < 15)

private def pairedBoxes (leftCap rightCap : Bool) : PortBracket.Diagram :=
  let left := fiveOneTwoDiagram
  let right := mirrorDiagram left
  ⟨claspFace ++ taggedBoundary 16 left ++ taggedBoundary 17 right,
    attach 16 0 15 left ++ attach 17 2 15 right ++
      boxPairWires 16 left leftCap ++ boxPairWires 17 right rightCap,[]⟩

private def basisRows (leftCap rightCap : Bool) : Rows 3 :=
  BoundaryMatchingTransfer.smoothingRows (basisClosure leftCap rightCap)

private def appendedCaps (leftCap rightCap : Bool) : PortBracket.Diagram :=
  let rows := basisRows leftCap rightCap
  ⟨claspFace ++ (List.range rows.length).flatMap (fun i => (List.range 4).map (fun j => (16+i,j))),
    openEdges 15 rows ++ closeEdges 3 (15+rows.length),[]⟩

private theorem basisSummary (leftCap rightCap : Bool) :
    (pairedBoxes leftCap rightCap).checkValid = true ∧
    (appendedCaps leftCap rightCap).checkValid = true ∧ claspFace.Nodup ∧
    (claspInterior ++ (pairedBoxes leftCap rightCap).vertices).Nodup ∧
    (claspInterior ++ (appendedCaps leftCap rightCap).vertices).Nodup ∧
    (claspInterior ++ (appendedCaps leftCap rightCap).vertices).Perm
      (closedVertices 3 (15+(basisRows leftCap rightCap).length)) ∧
    (pairedBoxes leftCap rightCap).boundaryWires claspFace =
      (appendedCaps leftCap rightCap).boundaryWires claspFace ∧
    (pairedBoxes leftCap rightCap).internalComponents claspFace = [] ∧
    (appendedCaps leftCap rightCap).internalComponents claspFace = [] := by
  cases leftCap <;> cases rightCap <;> decide +kernel

private theorem claspBasisRegion_count (rs : Rows 3) (height : rs.length = 15)
    (leftCap rightCap : Bool) :
    graphComponentCount (claspInterior ++ (pairedBoxes leftCap rightCap).vertices)
        (openEdges 0 rs ++ (pairedBoxes leftCap rightCap).wires) =
      componentCount (rs ++ basisRows leftCap rightCap) := by
  let boxes := pairedBoxes leftCap rightCap
  let capRows := basisRows leftCap rightCap
  let caps := appendedCaps leftCap rightCap
  have h := basisSummary leftCap rightCap
  obtain ⟨boxesValid,capsValid,faceND,boxesND,capsND,capsPerm,same,noClosed,noClosed'⟩ := h
  have boxesSub : claspFace ⊆ boxes.vertices := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have capsSub : claspFace ⊆ caps.vertices := fun _ h => List.mem_append_left _ h
  have grid : (claspInterior ++ claspFace).Perm (closedVertices 3 15) := by decide +kernel
  have exterior : PortBracket.validEdges (claspInterior ++ claspFace) (openEdges 0 rs) = true := by
    rw [PortBracket.validEdges_iff]
    intro e he
    have hv := openEdges_valid rs e he
    rw [height] at hv
    exact ⟨grid.mem_iff.mpr hv.1,grid.mem_iff.mpr hv.2⟩
  have reducedLeft := boxes.graphComponentCount_boundary (boxes.valid_of_check boxesValid)
    claspFace claspInterior boxesSub faceND boxesND _ exterior
  have reducedRight := caps.graphComponentCount_boundary (caps.valid_of_check capsValid)
    claspFace claspInterior capsSub faceND capsND _ exterior
  rw [same, noClosed, List.length_nil, Nat.add_zero] at reducedLeft
  rw [noClosed', List.length_nil, Nat.add_zero] at reducedRight
  rw [reducedLeft, ← reducedRight, ← closedComponents_length, closedComponents]
  have edges : closedEdges (rs ++ capRows) = openEdges 0 rs ++ caps.wires := by
    change openEdges 0 (rs ++ capRows) ++ closeEdges 3 (rs ++ capRows).length = _
    rw [openEdges_append, Nat.zero_add, List.length_append, height, List.append_assoc]
    rfl
  have target : (claspInterior ++ caps.vertices).Perm (closedVertices 3 (rs ++ capRows).length) := by
    rwa [List.length_append, height]
  have targetND := target.nodup_iff.mp capsND
  have endpoints : ∀ e ∈ closedEdges (rs ++ capRows), e.1 ∈ closedVertices 3 (rs ++ capRows).length ∧
      e.2 ∈ closedVertices 3 (rs ++ capRows).length := fun _ h => closedEdges_endpoints h
  change graphComponentCount (claspInterior ++ caps.vertices) (openEdges 0 rs ++ caps.wires) = _
  rw [← edges]
  exact ComponentGraph.graphComponentCount_eq_of_projection _ _ _ _ capsND targetND
    (fun e he => let hs := endpoints e he; ⟨target.mem_iff.mpr hs.1,target.mem_iff.mpr hs.2⟩) endpoints id
    (fun _ => target.mem_iff.mp) (fun y hy => ⟨y,target.mem_iff.mpr hy,rfl⟩)
    (fun x _ y _ same => (show x = y from same) ▸ ComponentGraph.Connected.refl x)
    (fun _ he => .edge he)
    (fun e he => ⟨e.1,target.mem_iff.mpr (endpoints e he).1,e.2,target.mem_iff.mpr (endpoints e he).2,rfl,rfl,.edge he⟩)

private theorem validEdges_subset (a b : List Vertex) (edges : List Edge) (sub : a ⊆ b)
    (ok : PortBracket.validEdges a edges = true) : PortBracket.validEdges b edges = true := by
  rw [PortBracket.validEdges_iff] at ok ⊢
  exact fun e h => ⟨sub (ok e h).1,sub (ok e h).2⟩

private theorem graphCount_perm {xs ys : List Vertex} {es fs : List Edge} (nd : xs.Nodup)
    (vertices : xs.Perm ys) (edges : es.Perm fs) (ok : PortBracket.validEdges xs es = true) :
    graphComponentCount xs es = graphComponentCount ys fs := by
  have pairs := (PortBracket.validEdges_iff ..).mp ok
  have valid : PortBracket.validEdges ys fs = true := by
    rw [PortBracket.validEdges_iff]
    exact fun e he => let h := pairs e (edges.mem_iff.mpr he); ⟨vertices.mem_iff.mp h.1,vertices.mem_iff.mp h.2⟩
  have eq := PortBracket.circleCount_congr nd vertices (a := es) (b := fs) (fun _ =>
    or_congr edges.mem_iff edges.mem_iff)
  simpa only [PortBracket.circleCount, ok, valid, ↓reduceIte] using eq

private theorem claspState_count (rs : Rows 3) (height : rs.length = 15)
    (x y : List Wire × Int)
    (xChecked : boxStateCheck 16 fiveOneTwoDiagram x = true)
    (yChecked : boxStateCheck 17 (mirrorDiagram fiveOneTwoDiagram) y = true) :
    let t := fiveOneTwoDiagram
    let m := mirrorDiagram t
    let left := resolvedBox 16 t x
    let right := resolvedBox 17 m y
    let leftParts := resolvedComponents t x.1
    let rightParts := resolvedComponents m y.1
    let leftCap := !(northwestPart t leftParts).contains (vertexOf t.boundary.ne)
    let rightCap := !(northwestPart m rightParts).contains (vertexOf m.boundary.ne)
    let exterior := openEdges 0 rs ++ (attach 16 0 15 t ++ attach 17 2 15 m)
    PortBracket.circleCount (closedVertices 3 15 ++ left.vertices ++ right.vertices)
        (exterior ++ left.wires ++ right.wires) =
      componentCount (rs ++ basisRows leftCap rightCap) + closedParts t leftParts + closedParts m rightParts := by
  let t := fiveOneTwoDiagram
  let m := mirrorDiagram t
  let left := resolvedBox 16 t x
  let right := resolvedBox 17 m y
  let leftParts := resolvedComponents t x.1
  let rightParts := resolvedComponents m y.1
  let leftCap := !(northwestPart t leftParts).contains (vertexOf t.boundary.ne)
  let rightCap := !(northwestPart m rightParts).contains (vertexOf m.boundary.ne)
  let grid := closedVertices 3 15
  let leftEnds := taggedBoundary 16 t
  let rightEnds := taggedBoundary 17 m
  let leftPairs := boxPairWires 16 t leftCap
  let rightPairs := boxPairWires 17 m rightCap
  let joins := attach 16 0 15 t ++ attach 17 2 15 m
  let exterior := openEdges 0 rs ++ joins
  change PortBracket.circleCount (grid ++ left.vertices ++ right.vertices) (exterior ++ left.wires ++ right.wires) = _
  have onGrid : PortBracket.validEdges grid (openEdges 0 rs) = true := by
    rw [PortBracket.validEdges_iff]
    intro e he
    simpa only [height] using openEdges_valid rs e he
  have leftGrid : left.vertices = (List.range 32).map (fun i => (16,i)) := rfl
  have rightGrid : right.vertices = (List.range 32).map (fun i => (17,i)) := rfl
  have endsLeft : leftEnds ⊆ left.vertices := by
    have ok : leftEnds.all left.vertices.contains = true := by rw [leftGrid]; decide +kernel
    intro v h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp ok v h)
  have endsRight : rightEnds ⊆ right.vertices := by
    have ok : rightEnds.all right.vertices.contains = true := by rw [rightGrid]; decide +kernel
    intro v h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp ok v h)
  have joinsValid : PortBracket.validEdges (grid ++ rightEnds ++ leftEnds) joins = true := by decide +kernel
  have rightPairValid : ∀ cap, PortBracket.validEdges (grid ++ rightEnds ++ leftEnds) (boxPairWires 17 m cap) = true := by
    intro cap
    cases cap <;> decide +kernel
  have baseExterior : PortBracket.validEdges (grid ++ rightEnds ++ leftEnds) exterior = true := by
    unfold exterior
    rw [PortBracket.validEdges_append, joinsValid, Bool.and_true]
    exact validEdges_subset _ _ _ (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) onGrid
  have onEnds : PortBracket.validEdges (grid ++ rightEnds ++ leftEnds) (exterior ++ rightPairs) = true := by
    rw [PortBracket.validEdges_append, baseExterior, rightPairValid rightCap, Bool.and_self]
  have leftValid : PortBracket.validEdges left.vertices left.wires = true := by
    simp only [boxStateCheck, Bool.and_eq_true] at xChecked
    exact (left.valid_of_check xChecked.1.1).wires
  have rightExterior : PortBracket.validEdges (grid ++ left.vertices ++ rightEnds) (exterior ++ left.wires) = true := by
    rw [PortBracket.validEdges_append, Bool.and_eq_true]
    refine ⟨?_,validEdges_subset _ _ _ (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) leftValid⟩
    apply validEdges_subset (grid ++ rightEnds ++ leftEnds) _ _ _ baseExterior
    intro v hv
    rcases List.mem_append.mp hv with prior | onLeft
    · rcases List.mem_append.mp prior with inGrid | onRight
      · exact List.mem_append_left _ (List.mem_append_left _ inGrid)
      · exact List.mem_append_right _ onRight
    · exact List.mem_append_left _ (List.mem_append_right _ (endsLeft onLeft))
  have rightValid : PortBracket.validEdges right.vertices right.wires = true := by
    simp only [boxStateCheck, Bool.and_eq_true] at yChecked
    exact (right.valid_of_check yChecked.1.1).wires
  have sourceValid : PortBracket.validEdges (grid ++ left.vertices ++ right.vertices)
      (exterior ++ left.wires ++ right.wires) = true := by
    rw [PortBracket.validEdges_append, Bool.and_eq_true]
    exact ⟨validEdges_subset _ _ _ (fun v h => (List.mem_append.mp h).elim
      (List.mem_append_left _) (fun mem => List.mem_append_right _ (endsRight mem))) rightExterior,
      validEdges_subset _ _ _ (fun _ h => List.mem_append_right _ h) rightValid⟩
  have contractRight := box_graphComponentCount 17 m y (grid ++ left.vertices) (exterior ++ left.wires)
    endsRight (by decide +kernel) (by rw [leftGrid, rightGrid]; decide +kernel) rightExterior yChecked
  have contractLeft := box_graphComponentCount 16 t x (grid ++ rightEnds) (exterior ++ rightPairs)
    endsLeft (by decide +kernel) (by rw [leftGrid]; decide +kernel) onEnds xChecked
  have edgesFirst : PortBracket.validEdges (grid ++ rightEnds ++ left.vertices) (exterior ++ rightPairs ++ left.wires) = true := by
    rw [PortBracket.validEdges_append, Bool.and_eq_true]
    exact ⟨validEdges_subset _ _ _ (fun v h => (List.mem_append.mp h).elim
      (List.mem_append_left _) (fun mem => List.mem_append_right _ (endsLeft mem))) onEnds,
      validEdges_subset _ _ _ (fun _ h => List.mem_append_right _ h) leftValid⟩
  rw [PortBracket.circleCount, sourceValid, ite_eq_left (rfl : true = true), contractRight]
  have moveVerts : (grid ++ rightEnds ++ left.vertices).Perm (grid ++ left.vertices ++ rightEnds) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := rightEnds) (l₂ := left.vertices)).append_left grid
  have moveEdges : (exterior ++ rightPairs ++ left.wires).Perm (exterior ++ left.wires ++ rightPairs) := by
    simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := rightPairs) (l₂ := left.wires)).append_left exterior
  rw [← graphCount_perm (by rw [leftGrid]; decide +kernel) moveVerts moveEdges edgesFirst]
  rw [contractLeft]
  have preBasis : (grid ++ rightEnds ++ leftEnds).Perm (claspInterior ++ (pairedBoxes leftCap rightCap).vertices) := by
    change (grid ++ rightEnds ++ leftEnds).Perm (claspInterior ++ (claspFace ++ leftEnds ++ rightEnds))
    decide +kernel
  have toBasis : (exterior ++ rightPairs ++ leftPairs).Perm (openEdges 0 rs ++ (pairedBoxes leftCap rightCap).wires) := by
    change (exterior ++ rightPairs ++ leftPairs).Perm (openEdges 0 rs ++ (joins ++ leftPairs ++ rightPairs))
    simpa only [exterior, List.append_assoc] using (List.perm_append_comm (l₁ := rightPairs) (l₂ := leftPairs)).append_left exterior
  have leftPairValid : ∀ cap, PortBracket.validEdges (grid ++ rightEnds ++ leftEnds) (boxPairWires 16 t cap) = true := by
    intro cap
    cases cap <;> decide +kernel
  have finalEdges : PortBracket.validEdges (grid ++ rightEnds ++ leftEnds) (exterior ++ rightPairs ++ leftPairs) = true := by
    rw [PortBracket.validEdges_append, onEnds, leftPairValid, Bool.and_self]
  rw [graphCount_perm (by decide +kernel) preBasis toBasis finalEdges, claspBasisRegion_count rs height]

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
  ⟨claspDiagramVertices w,
    w.zipIdx.flatMap (fun (c,r) => PortBracket.parallelWires r c.index) ++
      attach (height+1) 0 height left ++ attach (height+2) 2 height right ++
      left.wires.map (taggedWire (height+1)) ++ right.wires.map (taggedWire (height+2)),
    w.zipIdx.map (fun (c,r) => PortBracket.braidCrossing r c) ++
      left.crossings.map (taggedCrossing (height+1)) ++ right.crossings.map (taggedCrossing (height+2))⟩

private def capForState (t : TangleDiagram) (s : List Wire × Int) : Bool :=
  !(northwestPart t (resolvedComponents t s.1)).contains (vertexOf t.boundary.ne)

private def loopsForState (t : TangleDiagram) (s : List Wire × Int) : Nat :=
  closedParts t (resolvedComponents t s.1)

private def expandedClaspCoefficient (w : BraidWord 3) (e : Int) : Int :=
  let t := fiveOneTwoDiagram
  let m := mirrorDiagram t
  ((tangleStates t.crossings).map fun x =>
    ((tangleStates m.crossings).map fun y =>
      BracketStateSum.stateSum w (fun rows p =>
        loopPowerCoefficient (componentCount (rows ++ basisRows (capForState t x) (capForState m y)) +
          loopsForState t x + loopsForState m y - 1) (e - (p + (x.2+y.2))))).sum).sum

private theorem clasp_wire_order (vs : List Vertex) (edges x y parallel leftJoin rightJoin leftWires rightWires : List Edge)
    (nd : vs.Nodup) :
    PortBracket.circleCount vs ((edges ++ (x ++ y)) ++ (parallel ++ leftJoin ++ rightJoin ++ leftWires ++ rightWires)) =
    PortBracket.circleCount vs ((edges ++ parallel) ++ (leftJoin ++ rightJoin) ++
      (leftWires ++ x) ++ (rightWires ++ y)) := by
  apply PortBracket.circleCount_congr nd (.refl _)
  intro edge
  simp only [PortBracket.undirected_append, or_assoc, or_left_comm, or_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000 in
private theorem clasp_port_expansion (w : BraidWord 3) (height : w.length = 15) (e : Int) :
    (claspPortDiagram w).bracket e = expandedClaspCoefficient w e := by
  let t := fiveOneTwoDiagram
  let m := mirrorDiagram t
  let grid := closedVertices 3 15
  let a := w.zipIdx.map (fun (c,i) => PortBracket.braidCrossing i c)
  let u := t.crossings.map (taggedCrossing 16)
  let v := m.crossings.map (taggedCrossing 17)
  let joins := attach 16 0 15 t ++ attach 17 2 15 m
  let parallels := w.zipIdx.flatMap (fun (c,i) => PortBracket.parallelWires i c.index)
  let vs := grid ++ (resolvedBox 16 t ([],0)).vertices ++ (resolvedBox 17 m ([],0)).vertices
  let fixed := parallels ++ (attach 16 0 15 t) ++ (attach 17 2 15 m) ++
    t.wires.map (taggedWire 16) ++ m.wires.map (taggedWire 17)
  have main : (claspPortDiagram w).bracket e = PortBracket.stateSum (a ++ u ++ v)
      (fun edges p => loopPowerCoefficient (PortBracket.circleCount vs (edges ++ fixed)-1) (e-p)) := by
    simp only [PortBracket.Diagram.bracket, claspPortDiagram, claspDiagramVertices, height]
    rfl
  rw [main, List.append_assoc, PortBracket.stateSum_append, PortBracket.stateSum_interchange,
    PortBracket.stateSum_append, box_stateSum]
  unfold expandedClaspCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  change PortBracket.stateSum (m.crossings.map (taggedCrossing 17)) (fun b q =>
    PortBracket.stateSum a (fun a p =>
      loopPowerCoefficient (PortBracket.circleCount vs (a ++ (x.1.map (taggedWire 16) ++ b) ++ fixed)-1)
        (e-(p+(x.2+q))))) = _
  rw [box_stateSum 17 m.crossings]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y hy
  let left := resolvedBox 16 t x
  let right := resolvedBox 17 m y
  have nd : vs.Nodup := by decide +kernel
  let weight (edges : List Edge) (p : Int) :=
    loopPowerCoefficient (PortBracket.circleCount vs ((edges ++ joins) ++ left.wires ++ right.wires)-1)
      (e-(p+(x.2+y.2)))
  have reorder : PortBracket.stateSum a (fun outer p =>
      loopPowerCoefficient (PortBracket.circleCount vs
        ((outer ++ (x.1.map (taggedWire 16) ++ y.1.map (taggedWire 17))) ++ fixed)-1) (e-(p+(x.2+y.2)))) =
      PortBracket.stateSum a (fun outer p => weight (outer ++ parallels) p) := by
    apply congrArg (PortBracket.stateSum a)
    funext edges p
    unfold weight
    apply congrArg (fun n => loopPowerCoefficient (n-1) (e-(p+(x.2+y.2))))
    exact clasp_wire_order _ _ _ _ _ _ _ _ _ nd
  change PortBracket.stateSum a (fun outer p =>
      loopPowerCoefficient (PortBracket.circleCount vs
        ((outer ++ (x.1.map (taggedWire 16) ++ y.1.map (taggedWire 17))) ++ fixed)-1) (e-(p+(x.2+y.2)))) = _
  rw [reorder]
  change PortBracket.stateSum ((w.zipIdx 0).map (fun (c,i) => PortBracket.braidCrossing i c))
    (fun outer p => weight (outer ++ (w.zipIdx 0).flatMap (fun (c,i) => PortBracket.parallelWires i c.index)) p) = _
  rw [PortBracket.stateSum_braidRows w 0 weight]
  · unfold BracketStateSum.stateSum
    apply congrArg List.sum
    apply List.map_congr_left
    intro state hs
    have hl := PortBracket.bracketStates_rows_length w state hs
    rw [height] at hl
    have hxCheck := List.all_eq_true.mp unitCandidate_left_box_checked x hx
    have hyCheck := List.all_eq_true.mp unitCandidate_right_box_checked y hy
    have count := claspState_count state.1 hl x y hxCheck hyCheck
    change PortBracket.circleCount (grid ++ left.vertices ++ right.vertices)
        (openEdges 0 state.1 ++ joins ++ left.wires ++ right.wires) =
      componentCount (state.1 ++ basisRows (capForState t x) (capForState m y)) +
        loopsForState t x + loopsForState m y at count
    dsimp only [weight]
    rw [show vs = grid ++ left.vertices ++ right.vertices from rfl, count]
  · intro xs ys perm p
    unfold weight
    rw [PortBracket.circleCount_perm _ nd (perm.append_right _ |>.append_right _ |>.append_right _)]

private def statePolynomial (t : TangleDiagram) (s : List Wire × Int) : SparseLaurent.Polynomial :=
  SparseLaurent.shiftTerms (SparseLaurent.loopPolynomial (loopsForState t s)) s.2 1

private theorem box_fold_convolution (t : TangleDiagram) (basis : Bool → SparseLaurent.Polynomial)
    (states : List (List Wire × Int)) (acc : BracketVector) (e : Int) :
    let x := states.foldl (bracketState t) acc
    SparseLaurent.convolution (basis false) x.through e + SparseLaurent.convolution (basis true) x.capCup e =
      (SparseLaurent.convolution (basis false) acc.through e + SparseLaurent.convolution (basis true) acc.capCup e) +
        (states.map fun s => SparseLaurent.convolution (basis (capForState t s)) (statePolynomial t s) e).sum := by
  induction states generalizing acc with
  | nil => simp
  | cons s tail ih =>
    simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
    unfold bracketState capForState statePolynomial loopsForState
    cases h : (northwestPart t (resolvedComponents t s.1)).contains (vertexOf t.boundary.ne) <;>
      simp only [h, Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
        SparseLaurent.convolution_addShift_right, SparseLaurent.convolution_shift_right, Int.one_mul] <;> omega

private theorem diagramBracket_convolution (t : TangleDiagram) (basis : Bool → SparseLaurent.Polynomial) (e : Int) :
    SparseLaurent.convolution (basis false) (diagramBracket t).through e +
      SparseLaurent.convolution (basis true) (diagramBracket t).capCup e =
    ((tangleStates t.crossings).map fun s => SparseLaurent.convolution (basis (capForState t s)) (statePolynomial t s) e).sum := by
  have h := box_fold_convolution t basis (tangleStates t.crossings) ⟨[],[]⟩ e
  simpa only [diagramBracket, ← SparseLaurent.convolution_comm [],
    SparseLaurent.convolution_nil_left, Int.zero_add] using h

private theorem sum_map_pair (xs : List α) (f g : α → Int) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_map_swap (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.sum_cons, Int.zero_add]; exact ih
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, sum_map_pair, ih]

private theorem clasp_box_convolution (w : BraidWord 3) (e : Int) :
    SparseLaurent.coefficient (claspDiagramBracket w) e =
    let t := fiveOneTwoDiagram
    let m := mirrorDiagram t
    ((tangleStates t.crossings).map fun x => ((tangleStates m.crossings).map fun y =>
      SparseLaurent.convolution (SparseLaurent.multiplyTerms
        (claspBasisPolynomialFor w (capForState t x) (capForState m y)) (statePolynomial t x))
        (statePolynomial m y) e).sum).sum := by
  let t := fiveOneTwoDiagram
  let m := mirrorDiagram t
  let basis := claspBasisPolynomialFor w
  let left := diagramBracket t
  let right := diagramBracket m
  let tx := tangleStates t.crossings
  let ty := tangleStates m.crossings
  let term (x y : List Wire × Int) := SparseLaurent.convolution
    (SparseLaurent.multiplyTerms (basis (capForState t x) (capForState m y)) (statePolynomial t x))
    (statePolynomial m y) e
  let group (p : Bool) (x : SparseLaurent.Polynomial) :=
    (ty.map fun y => SparseLaurent.convolution
      (SparseLaurent.multiplyTerms (basis p (capForState m y)) x) (statePolynomial m y) e).sum
  have cutRight (cap : Bool) (x : SparseLaurent.Polynomial) :=
    diagramBracket_convolution m (fun b => SparseLaurent.multiplyTerms (basis cap b) x) e
  have first : SparseLaurent.coefficient (claspDiagramBracket w) e = group false left.through + group true left.capCup := by
    unfold claspDiagramBracket claspBracketFor
    rw [coefficient_claspBracketFromBasis]
    rw [cutRight false left.through, cutRight true left.capCup]
  have cutLeft (y : List Wire × Int) :
      SparseLaurent.convolution (SparseLaurent.multiplyTerms (basis false (capForState m y)) left.through)
        (statePolynomial m y) e +
      SparseLaurent.convolution (SparseLaurent.multiplyTerms (basis true (capForState m y)) left.capCup)
        (statePolynomial m y) e = (tx.map fun x => term x y).sum := by
    have rotate (q p : SparseLaurent.Polynomial) :
        SparseLaurent.convolution (SparseLaurent.multiplyTerms q p) (statePolynomial m y) e =
          SparseLaurent.convolution (SparseLaurent.multiplyTerms (statePolynomial m y) q) p e := by
      rw [SparseLaurent.convolution_comm (SparseLaurent.multiplyTerms q p),
        ← SparseLaurent.convolution_multiplyTerms_left]
    rw [rotate, rotate]
    rw [diagramBracket_convolution t (fun p => SparseLaurent.multiplyTerms (statePolynomial m y)
      (basis p (capForState m y))) e]
    apply congrArg List.sum
    apply List.map_congr_left
    intro x hx
    exact (rotate _ _).symm
  rw [first]
  unfold group
  rw [← sum_map_pair, sum_map_swap tx ty term]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  exact cutLeft y
private theorem convolution_claspBasis_states (w : BraidWord 3) (leftCap rightCap : Bool)
    (weights : SparseLaurent.Polynomial) (e : Int) :
    SparseLaurent.convolution weights (claspBasisPolynomialFor w leftCap rightCap) e =
      ((bracketStates w).map fun (rows,p) => SparseLaurent.convolution weights
        (SparseLaurent.loopPolynomial (componentCount (rows ++ basisRows leftCap rightCap)-1)) (e-p)).sum := by
  let term (state : Rows 3 × Int) := SparseLaurent.shiftTerms
    (SparseLaurent.loopPolynomial (componentCount (state.1 ++ basisRows leftCap rightCap)-1)) state.2 1
  have coefficientTerms (xs : List (Rows 3 × Int)) (d : Int) :
      SparseLaurent.coefficient (xs.flatMap term) d =
       (xs.map fun (rows,p) => loopPowerCoefficient (componentCount (rows ++ basisRows leftCap rightCap)-1) (d-p)).sum := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      obtain ⟨rows,p⟩ := a
      simp only [List.flatMap_cons, SparseLaurent.coefficient_append, term, SparseLaurent.coefficient_shiftTerms,
        SparseLaurent.coefficient_loopPolynomial, Int.one_mul, ih, List.map_cons, List.sum_cons]
  have exactCoeff : SparseLaurent.coefficient (claspBasisPolynomialFor w leftCap rightCap) =
      SparseLaurent.coefficient ((bracketStates w).flatMap term) := by
    funext d
    rw [coefficientTerms, claspBasisPolynomialFor_correct]
    rfl
  have distribute (xs : List (Rows 3 × Int)) : SparseLaurent.convolution weights (xs.flatMap term) e =
      (xs.map fun (rows,p) => SparseLaurent.convolution weights
        (SparseLaurent.loopPolynomial (componentCount (rows ++ basisRows leftCap rightCap)-1)) (e-p)).sum := by
    induction xs with
    | nil => rw [List.flatMap_nil, SparseLaurent.convolution_comm, SparseLaurent.convolution_nil_left]; rfl
    | cons a xs ih =>
      obtain ⟨rows,p⟩ := a
      simp only [List.flatMap_cons, SparseLaurent.convolution_append_right, term, SparseLaurent.convolution_shift_right,
        Int.one_mul, ih, List.map_cons, List.sum_cons]
  rw [SparseLaurent.convolution_congr rfl exactCoeff, distribute]

private theorem componentCount_positive (rs : Rows 3) : 0 < componentCount rs := by
  rw [← closedComponents_length, closedComponents]
  have perm := fold_flatten_vertices (closedVertices 3 rs.length) (closedEdges rs)
  have mem : (0,0) ∈ closedVertices 3 rs.length := mem_closedVertices.mpr ⟨Nat.zero_le _,by decide⟩
  exact List.length_pos_iff.mpr (fun zero => by
    have on := perm.mem_iff.mpr mem
    simp [zero] at on)

private theorem clasp_box_convolution_term (w : BraidWord 3) (e : Int)
    (t m : TangleDiagram) (x y : List Wire × Int) :
    SparseLaurent.convolution (SparseLaurent.multiplyTerms
      (claspBasisPolynomialFor w (capForState t x) (capForState m y)) (statePolynomial t x))
      (statePolynomial m y) e =
    BracketStateSum.stateSum w (fun rows p =>
      loopPowerCoefficient (componentCount (rows ++ basisRows (capForState t x) (capForState m y)) +
        loopsForState t x + loopsForState m y - 1) (e - (p + (x.2+y.2)))) := by
  let l := loopsForState t x
  let r := loopsForState m y
  let shared := SparseLaurent.shiftTerms (SparseLaurent.loopPolynomial (l+r)) (x.2+y.2) 1
  have equivalence : SparseLaurent.coefficient (SparseLaurent.multiplyTerms (statePolynomial t x) (statePolynomial m y)) =
      SparseLaurent.coefficient shared := by
    funext e
    rw [SparseLaurent.coefficient_multiplyTerms]
    simp only [statePolynomial, SparseLaurent.convolution_shift_left, SparseLaurent.convolution_shift_right,
      Int.one_mul, SparseLaurent.convolution_loopPolynomial, shared, l, r, SparseLaurent.coefficient_shiftTerms,
      SparseLaurent.coefficient_loopPolynomial, show e-y.2-x.2 = e-(x.2+y.2) by omega]
  rw [SparseLaurent.convolution_multiplyTerms_left, SparseLaurent.convolution_comm,
    SparseLaurent.convolution_congr equivalence rfl]
  unfold shared
  rw [SparseLaurent.convolution_shift_left, Int.one_mul, convolution_claspBasis_states]
  unfold BracketStateSum.stateSum
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨rows,p⟩ _
  dsimp only
  rw [SparseLaurent.convolution_loopPolynomial]
  have positive := componentCount_positive (rows ++ basisRows (capForState t x) (capForState m y))
  congr 1 <;> (try dsimp [l,r]) <;> omega

/-- The state sum of the port drawing agrees coefficient by coefficient
with the four clasp pairings and the two independently resolved boxes. -/
theorem claspPortDiagram_bracket_eq (w : BraidWord 3) (height : w.length = 15) :
    (claspPortDiagram w).bracket = SparseLaurent.coefficient (claspDiagramBracket w) := by
  funext e
  rw [clasp_port_expansion w height e, clasp_box_convolution w e]
  unfold expandedClaspCoefficient
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  exact (clasp_box_convolution_term w e _ _ x y).symm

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
