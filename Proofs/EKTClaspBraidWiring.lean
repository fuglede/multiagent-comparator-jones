import Proofs.BraidWireSegments
import Proofs.GaussWireMatching
import Proofs.EKTClaspBraid
import Proofs.BoundedMergeSort

/-! The braid's wire segments and the Gauss diagram's fixed wires are
identified by the outgoing crossing port at the beginning of each wire. -/

namespace Jones.EKT

open PortBracket GaussReidemeister BoundedMergeSort

private def braidSide : Diagram := segmentBraidCached unitCandidateBraid

private def gaussSide : Diagram := (portDiagram unitCandidateBraidCode).compressMatching

private def renameSegment (v : Vertex) : Vertex :=
  match unitCandidateBraid.word[v.1-1]? with
  | none => (249,v.2)
  | some c =>
    let over := (c.sign == .positive) == (v.2 == c.index.val)
    (unitCandidateBraidLabels[v.1-1]!, if over then 1 else 3)

private def renamedBraid : Diagram := braidSide.relabelVertices renameSegment

private def vertexKey (v : Vertex) : Nat := 4*v.1+v.2

private def vertexOrder (a b : Vertex) : Bool := vertexKey a ≤ vertexKey b

private def crossingKey (c : PortBracket.Crossing) : Nat :=
  (((vertexKey c.topLeft*1024+vertexKey c.topRight)*1024+vertexKey c.bottomLeft)*1024+
    vertexKey c.bottomRight)*2 + (if c.sign == .positive then 1 else 0)

private def crossingOrder (a b : PortBracket.Crossing) : Bool := crossingKey a ≤ crossingKey b

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem visitKeys_checked :
    sort (· ≤ ·) 9 (unitCandidateBraidCode.map Event.visitKey) = List.range 498 := by
  decide +kernel

theorem unitCandidateBraidCode_visitKeys :
    (unitCandidateBraidCode.map Event.visitKey).Perm (List.range (2*249)) := by
  change (unitCandidateBraidCode.map Event.visitKey).Perm (List.range 498)
  rw [← visitKeys_checked]
  exact (sort_perm _ _ _).symm

private theorem visits_nodup : (unitCandidateBraidCode.map Event.visitKey).Nodup :=
  unitCandidateBraidCode_visitKeys.nodup_iff.mpr List.nodup_range

private theorem under_exists (e : Event) (h : e ∈ unitCandidateBraidCode) (over : e.over = true) :
    2*e.crossing+1 ∈ unitCandidateBraidCode.map Event.visitKey := by
  have lt := List.mem_range.mp (unitCandidateBraidCode_visitKeys.mem_iff.mp
    (List.mem_map_of_mem (f := Event.visitKey) h))
  simp only [Event.visitKey, over, ↓reduceIte, Nat.add_zero] at lt
  exact unitCandidateBraidCode_visitKeys.mem_iff.mpr (List.mem_range.mpr (by omega))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem vertices_checked :
    sort vertexOrder 9 renamedBraid.vertices = sort vertexOrder 9 gaussSide.vertices := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem crossings_checked :
    sort crossingOrder 8 renamedBraid.crossings = sort crossingOrder 8 gaussSide.crossings := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem unitCandidateBraid_bracket_eq_Gauss :
    (braidDiagram unitCandidateBraid).bracket = (portDiagram unitCandidateBraidCode).bracket := by
  have gValid := portDiagram_valid unitCandidateBraidCode visits_nodup under_exists
  have gNodup := (portDiagram unitCandidateBraidCode).compressMatching_nodup gValid.nodup
    (portDiagram_wireEndpoints _)
  have vp := perm_of_eq _ _ _ _ vertices_checked
  have cp := perm_of_eq _ _ _ _ crossings_checked
  have nd := vp.nodup_iff.mpr gNodup
  calc
    _ = braidSide.bracket := segmentBraidCached_bracket _
    _ = renamedBraid.bracket := Diagram.relabelVertices_bracket _ _ (segmentBraidCached_valid _) nd
    _ = gaussSide.bracket := Diagram.bracket_congr nd vp (fun _ => Iff.rfl) cp
    _ = _ := (portDiagram_compressMatching_bracket _ visits_nodup under_exists).symm

end Jones.EKT
