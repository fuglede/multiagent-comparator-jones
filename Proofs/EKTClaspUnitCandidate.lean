import Proofs.EKTClaspLaurentTransfer
import Proofs.EKTClaspTwistTransfer
import Proofs.EKTLinkDiagram

/-! A one-component EKT diagram with Jones polynomial one. -/

namespace Jones.EKT

open SparseLaurent DirectedCutComponents ResolutionComponents SmoothingBlockReduction

/-- Three blocks at the first cut, on gaps two, one, and zero in order. -/
def unitCandidateClaspWord : BraidWord 3 :=
  twistBlock 2 [.positive] ++ twistBlock 1 [.negative] ++ twistBlock 0 (List.replicate 5 .negative) ++ claspWord

theorem unitCandidate_fast_bracket :
    claspBracketFast unitCandidateClaspWord tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) = [(9,-1)] := by
  decide +kernel

theorem unitCandidate_bracket :
    coefficient (claspBracketFor unitCandidateClaspWord tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) =
      coefficient [(9,-1)] := by
  rw [← claspBracketFast_correct, unitCandidate_fast_bracket]

def unitCandidateEdges : List Edge := claspDiagramEdges unitCandidateClaspWord

def unitCandidateVertices : List Vertex := claspDiagramVertices unitCandidateClaspWord

/-- Vertices of the orientation circuit in traversal order. -/
def unitCandidatePath : List Vertex := [
  (0,0),(1,0),(2,0),(3,1),(4,0),(5,1),(6,0),(7,1),
  (8,2),(9,2),(10,3),(11,3),(12,3),(13,3),(14,2),(15,1),
  (16,31),(16,28),(16,25),(16,26),(16,23),(16,20),(16,2),(16,1),
  (16,4),(16,7),(16,10),(16,9),(16,12),(16,15),(16,18),(16,17),
  (16,24),(16,27),(16,30),(16,29),(15,0),(14,0),(13,0),(12,1),
  (11,2),(10,1),(9,1),(8,0),(7,0),(6,1),(5,0),(4,1),
  (3,0),(2,1),(1,2),(0,3),(17,22),(17,21),(17,19),(17,16),
  (17,13),(17,14),(17,11),(17,8),(17,5),(17,6),(17,3),(17,0),
  (0,2),(1,3),(2,3),(3,3),(4,3),(5,3),(6,3),(7,3),
  (8,3),(9,3),(10,2),(11,1),(12,2),(13,2),(14,3),(15,3),
  (17,31),(17,28),(17,25),(17,26),(17,23),(17,20),(17,2),(17,1),
  (17,4),(17,7),(17,10),(17,9),(17,12),(17,15),(17,18),(17,17),
  (17,24),(17,27),(17,30),(17,29),(15,2),(14,1),(13,1),(12,0),
  (11,0),(10,0),(9,0),(8,1),(7,2),(6,2),(5,2),(4,2),
  (3,2),(2,2),(1,1),(0,1),(16,22),(16,21),(16,19),(16,16),
  (16,13),(16,14),(16,11),(16,8),(16,5),(16,6),(16,3),(16,0)]

private def pathEdges : List Vertex → List Edge
  | u :: v :: path => (u,v) :: pathEdges (v :: path)
  | _ => []

def unitCandidateCircuit : List Edge :=
  pathEdges unitCandidatePath ++ [(unitCandidatePath.getLast!,unitCandidatePath.head!)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem unitCandidate_circuit_orientation :
    unitCandidateCircuit.all (fun (u,v) => unitCandidateEdges.contains (u,v) || unitCandidateEdges.contains (v,u)) = true ∧
    unitCandidatePath.Nodup ∧ unitCandidateVertices.all unitCandidatePath.contains = true := by
  decide +kernel

private theorem along_path (edges : List Edge) (root : Vertex) (rest : List Vertex)
    (allowed : ∀ e ∈ pathEdges (root :: rest), e ∈ edges ∨ (e.2,e.1) ∈ edges)
    (v : Vertex) (mem : v ∈ root :: rest) : ComponentGraph.Connected edges root v := by
  induction rest generalizing root with
  | nil =>
    have same : v = root := List.mem_singleton.mp mem
    subst v
    exact .refl _
  | cons next rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact .refl _
    · have step := allowed (root,next) (List.mem_cons_self ..)
      have laterAllowed (e : Edge) (he : e ∈ pathEdges (next :: rest)) : e ∈ edges ∨ (e.2,e.1) ∈ edges :=
        allowed e (List.mem_cons_of_mem _ he)
      have nextConn := ih next laterAllowed later
      rcases step with f | b
      · exact .trans (.edge f) nextConn
      · exact .trans (.symm (.edge b)) nextConn

private theorem component_blocks_nodup (blocks : List (List Vertex)) (nd : blocks.flatten.Nodup)
    (nonempty : ∀ b ∈ blocks, b ≠ []) : blocks.Nodup := by
  induction blocks with
  | nil => simp
  | cons b blocks ih =>
    rw [List.flatten_cons, List.nodup_append] at nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih nd.2.1 (fun c hc => nonempty c (List.mem_cons_of_mem _ hc))⟩
    intro duplicate
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (nonempty b (List.mem_cons_self ..))
    exact nd.2.2 _ hv _ (List.mem_flatten.mpr ⟨b,duplicate,hv⟩) rfl

private theorem graph_single_component (vs : List Vertex) (edges : List Edge) (root : Vertex)
    (nd : vs.Nodup) (valid : ∀ e ∈ edges, e.1 ∈ vs ∧ e.2 ∈ vs) (start : root ∈ vs)
    (reaches : ∀ v ∈ vs, ComponentGraph.Connected edges root v) : graphComponentCount vs edges = 1 := by
  let blocks := edges.foldl joinComponents (ComponentGraph.singletons vs)
  have flat := fold_flatten_vertices vs edges
  have flatND : blocks.flatten.Nodup := flat.nodup_iff.mpr nd
  have nonempty : ∀ c ∈ blocks, c ≠ [] := flat_fold_nonempty vs edges valid
  obtain ⟨base,baseMem,baseRoot⟩ := List.mem_flatten.mp (flat.mem_iff.mpr start)
  have subset : blocks ⊆ [base] := by
    intro b hb
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ (nonempty b hb)
    have atVertex := flat.mem_iff.mp (List.mem_flatten.mpr ⟨b,hb,hv⟩)
    have together := (ComponentGraph.together_fold_iff_connected edges vs nd valid start).mpr (reaches v atVertex)
    obtain ⟨c,hc,rootIn,vertexIn⟩ := together
    have hb' := ComponentGraph.component_eq_of_mem blocks flatND hb hc hv vertexIn
    have hc' := ComponentGraph.component_eq_of_mem blocks flatND hc baseMem rootIn baseRoot
    simp only [List.mem_singleton]
    exact hb'.trans hc'
  have upper := (component_blocks_nodup blocks flatND nonempty).length_le_of_subset subset
  have lower := List.length_pos_iff.mpr (List.ne_nil_of_mem baseMem)
  change blocks.length = 1
  exact Nat.le_antisymm upper lower

theorem unitCandidate_component_count : graphComponentCount unitCandidateVertices unitCandidateEdges = 1 := by
  have nd : unitCandidateVertices.Nodup := by decide +kernel
  have valid : unitCandidateEdges.all (fun e => unitCandidateVertices.contains e.1 &&
      unitCandidateVertices.contains e.2) = true := by decide +kernel
  have start : (0,0) ∈ unitCandidateVertices := by decide +kernel
  refine graph_single_component _ _ (0,0) nd ?_ start ?_
  · intro e he
    simpa only [Bool.and_eq_true, List.contains_iff_mem] using List.all_eq_true.mp valid e he
  · intro v hv
    have visited := List.contains_iff_mem.mp (List.all_eq_true.mp unitCandidate_circuit_orientation.2.2 v hv)
    have allowed (e : Edge) (he : e ∈ pathEdges unitCandidatePath) :
        e ∈ unitCandidateEdges ∨ (e.2,e.1) ∈ unitCandidateEdges := by
      simpa only [Bool.or_eq_true, List.contains_iff_mem] using
        List.all_eq_true.mp unitCandidate_circuit_orientation.1 e (List.mem_append_left _ he)
    exact along_path unitCandidateEdges (0,0) unitCandidatePath.tail allowed v visited

/-- Crossing strands with reference directions and signs. -/
def unitCandidateCrossingStrands : List (Edge × Edge × Sign) :=
  let clasp := unitCandidateClaspWord.zipIdx.map fun (c,i) =>
    let j := c.index.val
    (((i,j),(i+1,j+1)),((i,j+1),(i+1,j)),c.sign)
  clasp ++ claspTangleCrossings unitCandidateClaspWord.length

theorem unitCandidate_crossing_count : unitCandidateCrossingStrands.length = 31 := by decide +kernel

private def orientedExactlyOnce (e : Edge) : Bool :=
  unitCandidateCircuit.contains e != unitCandidateCircuit.contains (e.2,e.1)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem unitCandidate_crossing_orientation :
    unitCandidateCrossingStrands.all (fun (u,v,_) => orientedExactlyOnce u && orientedExactlyOnce v) = true := by
  decide +kernel

def unitCandidateWrithe : Int := (unitCandidateCrossingStrands.map fun (u,v,s) =>
  if unitCandidateCircuit.contains u == unitCandidateCircuit.contains v then s.exponent else -s.exponent).sum

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem unitCandidate_writhe : unitCandidateWrithe = 3 := by decide +kernel

/-- The normalized Jones coefficient of this oriented clasp diagram. -/
def unitCandidateJones : Int → Int :=
  coefficient (addShift [] (claspDiagramBracket unitCandidateClaspWord)
    (-3*unitCandidateWrithe) (Khovanov.paritySign unitCandidateWrithe))

theorem unitCandidate_jones : unitCandidateJones = oneCoefficient := by
  have normalized : addShift [] [(9,-1)] (-3*3) (Khovanov.paritySign 3) = [(0,1)] := by decide +kernel
  have exactCoefficients : unitCandidateJones = coefficient [(0,1)] := by
    rw [← normalized, unitCandidateJones, unitCandidate_writhe, claspDiagramBracket_eq]
    funext e
    simp only [coefficient_addShift, unitCandidate_bracket]
  rw [exactCoefficients]
  funext e
  simp [coefficient, oneCoefficient]

end Jones.EKT
