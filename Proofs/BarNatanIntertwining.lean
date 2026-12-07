import Proofs.BarNatanLocalIntertwining
import Proofs.BarNatanConcreteDifferential

/-!
# Intertwining the Bar–Natan differentials on braid cochains

The change of basis fixes each resolution. Thus each matrix entry of
the intertwining identity reduces to an identity on one smoothing edge.
-/

namespace Jones.Khovanov.BarNatanBasisChange

open SmoothingOrientation ResolutionComponents ComponentGraph CutPermutation
open ResolutionLabelDegree BraidSaddleConnectivity BarNatanGeometricSaddles
open ConcreteCube BarNatanConcreteSaddles SaddleEnumeration ChainBasis Pivot
open Linearization (sum sum_map sum_congr sum_flatMap sum_swap sum_and_left sum_and_right)
open BraidCubeDifferential (leftSource rightSource)

variable {n : Nat} {word : BraidWord n}

private def statesAt (word : BraidWord n) (bits : Fin word.length → Bool) : List (State word) :=
  (labelings (closedComponents (rows word bits))).attach.map fun t => ⟨bits, t.val, t.property⟩

private theorem mem_statesAt {bits : Fin word.length → Bool} {s : State word} :
    s ∈ statesAt word bits ↔ s.bits = bits := by
  constructor
  · intro hm
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
    rfl
  · intro eq
    obtain ⟨bs, labels, valid⟩ := s
    change bs = bits at eq
    subst bs
    exact List.mem_map.mpr ⟨⟨labels, valid⟩, List.mem_attach _ _, rfl⟩

private theorem bridge_paths (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    let b := switchBridge _ (rowAt_spec word s.bits i)
    (∀ x y, Connected (closedEdges (rows word s.bits)) x y ↔
      Connected (b.sideEdges (splitAt i s)) x y) ∧
    (∀ x y, Connected (closedEdges (rows word t.bits)) x y ↔
      Connected (b.sideEdges (!splitAt i s)) x y) := by
  let b := switchBridge _ (rowAt_spec word s.bits i)
  have compare := switch_connectivity _ (rowAt_spec word s.bits i)
  have splitTest : splitAt i s = true ↔ Connected (graph (orientedRows word s.bits)) b.a b.b :=
    sameCircle_iff_connected _ (leftSource_mem word s.bits i)
  have flipped := orientedRows_raised i s t enabled raised
  change (∀ x y, Connected (graph (orientedRows word s.bits)) x y ↔
    Connected (b.sideEdges (splitAt i s)) x y) ∧
    (∀ x y, Connected (graph (orientedRows word t.bits)) x y ↔
      Connected (b.sideEdges (!splitAt i s)) x y)
  rw [flipped]
  rcases compare with ⟨cut, joined⟩ | ⟨joined, cut⟩
  · have merge : splitAt i s = false := Bool.eq_false_iff.mpr fun h =>
      b.separate ((cut _ _).mp (splitTest.mp h))
    simp only [Bridge.sideEdges, merge, Bool.not_false, Bool.false_eq_true, ite_false, ite_true]
    exact ⟨cut, joined⟩
  · have split : splitAt i s = true := splitTest.mpr ((joined _ _).mpr b.connected_join)
    simp only [Bridge.sideEdges, split, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    exact ⟨joined, cut⟩

private theorem local_eq_saddleWeight (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) (b : Bridge)
    (ha : b.a = leftSource word i) (hc : b.b = rightSource word i)
    (source : ∀ x y, Connected (graph (orientedRows word s.bits)) x y ↔
      Connected (b.sideEdges (splitAt i s)) x y) :
    localCoefficient rule i s t = saddleWeight b rule (splitAt i s) s.color t.color := by
  classical
  have rel : (∀ x y, Connected (graph (orientedRows word s.bits)) x y ↔ Connected b.edges x y) ∨
      (∀ x y, Connected (graph (orientedRows word s.bits)) x y ↔ Connected b.joined x y) := by
    cases h : splitAt i s
    · exact .inl (by simpa [h, Bridge.sideEdges] using source)
    · exact .inr (by simpa [h, Bridge.sideEdges] using source)
  apply Bool.eq_iff_iff.mpr
  rw [localCoefficient_iff, saddleWeight]
  simp only [Bool.and_eq_true, decide_eq_true_eq, BarNatanLocalAlgebra.pairSaddle]
  rw [← ha, ← hc]
  simp only [outside_cut_iff b rel]
  rfl

private theorem edge_intertwining_at (i : Fin word.length) (s t : State word)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    (sum (statesAt word t.bits) fun m => localCoefficient deformedRule i s m && coefficient m.labels t.labels) =
    (sum (statesAt word s.bits) fun m => coefficient s.labels m.labels && localCoefficient idempotentRule i m t) := by
  let b := switchBridge _ (rowAt_spec word s.bits i)
  obtain ⟨oldPaths, nextPaths⟩ := bridge_paths i s t enabled raised
  change (∀ x y, Connected (closedEdges (rows word s.bits)) x y ↔
    Connected (b.sideEdges (splitAt i s)) x y) at oldPaths
  change (∀ x y, Connected (closedEdges (rows word t.bits)) x y ↔
    Connected (b.sideEdges (!splitAt i s)) x y) at nextPaths
  have oldGrid : b.vertices = closedVertices n (rows word s.bits).length := by simp [b, switchBridge, rows]
  have nextGrid : b.vertices = closedVertices n (rows word t.bits).length := by simp [b, switchBridge, rows]
  have edgeLaw := saddle_intertwining b (rows word s.bits) (rows word t.bits) (splitAt i s)
    oldGrid nextGrid oldPaths nextPaths s.valid t.valid
  have ha : b.a = leftSource word i := rfl
  have hc : b.b = rightSource word i := rfl
  calc
    _ = sum (labelings (closedComponents (rows word t.bits))) (fun m =>
        saddleWeight b deformedRule (splitAt i s) s.color (vertexColor m) && coefficient m t.labels) := by
      rw [statesAt, sum_map, ← sum_labeling_attach]
      apply sum_congr
      intro m _
      rw [local_eq_saddleWeight deformedRule i s ⟨t.bits, m.val, m.property⟩ b ha hc oldPaths]
      rfl
    _ = sum (labelings (closedComponents (rows word s.bits))) (fun m =>
        coefficient s.labels m && saddleWeight b idempotentRule (splitAt i s) (vertexColor m) t.color) := edgeLaw
    _ = _ := by
      symm
      rw [statesAt, sum_map, ← sum_labeling_attach]
      apply sum_congr
      intro m _
      rw [local_eq_saddleWeight idempotentRule i ⟨s.bits, m.val, m.property⟩ t b ha hc oldPaths]
      rfl

private theorem sum_statesAt (bits : Fin word.length → Bool) (f : State word → Bool) :
    letI := Classical.propDecidable
    sum (states word) (fun s => decide (bits = s.bits) && f s) = sum (statesAt word bits) f := by
  classical
  rw [states_eq_flatMap]
  change sum ((BraidCubeStates.bitVectors word.length).flatMap (statesAt word)) _ = _
  rw [sum_flatMap, ← Linearization.sum_decide_eq _ (BraidCubeStates.bitVectors_nodup _)
    bits (BraidCubeStates.mem_bitVectors _ _) (fun bs => sum (statesAt word bs) f)]
  apply sum_congr
  intro bs _
  rw [← sum_and_left]
  apply sum_congr
  intro s hm
  rw [mem_statesAt.mp hm]

private noncomputable def cubeCoefficient (s t : State word) : Bool := by
  classical
  exact decide (s.bits = t.bits) && coefficient s.labels t.labels

private theorem edgeCoefficient_decide (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin word.length) (s t : State word) :
    letI := Classical.propDecidable
    edgeCoefficient rule i s t =
      (decide (s.bits i = false ∧ t.bits = raise s.bits i) && localCoefficient rule i s t) := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [edgeCoefficient_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem intertwine_entry (i : Fin word.length) (s t : State word) :
    (sum (states word) fun m => edgeCoefficient deformedRule i s m && cubeCoefficient m t) =
    (sum (states word) fun m => cubeCoefficient s m && edgeCoefficient idempotentRule i m t) := by
  classical
  have left : (sum (states word) fun m => edgeCoefficient deformedRule i s m && cubeCoefficient m t) =
      (sum (statesAt word t.bits) fun m => edgeCoefficient deformedRule i s m && coefficient m.labels t.labels) := by
    rw [← sum_statesAt t.bits]
    apply sum_congr
    intro m _
    apply Bool.eq_iff_iff.mpr
    simp only [cubeCoefficient, Bool.and_eq_true, decide_eq_true_eq]
    grind
  have right : (sum (states word) fun m => cubeCoefficient s m && edgeCoefficient idempotentRule i m t) =
      (sum (statesAt word s.bits) fun m => coefficient s.labels m.labels && edgeCoefficient idempotentRule i m t) := by
    rw [← sum_statesAt s.bits]
    apply sum_congr
    intro m _
    simp [cubeCoefficient, Bool.and_assoc]
  rw [left, right]
  have left' : (sum (statesAt word t.bits) fun m => edgeCoefficient deformedRule i s m && coefficient m.labels t.labels) =
      (decide (s.bits i = false ∧ t.bits = raise s.bits i) &&
        sum (statesAt word t.bits) (fun m => localCoefficient deformedRule i s m && coefficient m.labels t.labels)) := by
    rw [← sum_and_left]
    apply sum_congr
    intro m hm
    rw [edgeCoefficient_decide]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, mem_statesAt.mp hm, and_assoc]
  have right' : (sum (statesAt word s.bits) fun m => coefficient s.labels m.labels && edgeCoefficient idempotentRule i m t) =
      (decide (s.bits i = false ∧ t.bits = raise s.bits i) &&
        sum (statesAt word s.bits) (fun m => coefficient s.labels m.labels && localCoefficient idempotentRule i m t)) := by
    rw [← sum_and_left]
    apply sum_congr
    intro m hm
    rw [edgeCoefficient_decide]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, mem_statesAt.mp hm, and_assoc, and_left_comm]
  rw [left', right']
  by_cases switch : s.bits i = false ∧ t.bits = raise s.bits i
  · rw [edge_intertwining_at i s t switch.1 switch.2]
  · simp [switch]

private def applyMatrix (nodes : List α) (entry : α → α → Bool) (v : Vector α) : Vector α :=
  fun t => sum nodes (fun s => v s && entry s t)

private theorem applyMatrix_comp (nodes : List α) (a b : α → α → Bool) (v : Vector α) :
    applyMatrix nodes b (applyMatrix nodes a v) =
      applyMatrix nodes (fun s t => sum nodes (fun m => a s m && b m t)) v := by
  funext t
  unfold applyMatrix
  calc
    _ = sum nodes (fun m => sum nodes (fun s => (v s && a s m) && b m t)) := by
      apply sum_congr
      intro m _
      rw [sum_and_right]
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro s _
      simp only [Bool.and_assoc, sum_and_left]

private theorem changeCube_matrix (v : Vector (State word)) :
    changeCube v = applyMatrix (states word) cubeCoefficient v := by
  classical
  funext t
  unfold applyMatrix
  have entry (s : State word) : (v s && cubeCoefficient s t) =
      (decide (t.bits = s.bits) && (v s && coefficient s.labels t.labels)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [cubeCoefficient, Bool.and_eq_true, decide_eq_true_eq]
    grind
  rw [sum_congr (fun s _ => entry s), sum_statesAt t.bits]
  rw [statesAt, sum_map]
  rfl

private def totalCoefficient (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (s t : State word) : Bool :=
  sum (List.finRange word.length) (fun i => edgeCoefficient rule i s t)

private theorem extendWith_matrix (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (v : Vector (State word)) :
    extendWith rule v = applyMatrix (states word) (totalCoefficient rule) v := by
  funext t
  unfold extendWith applyMatrix totalCoefficient
  apply sum_congr
  intro s _
  rw [sum_and_left]

/-- The change of circle basis intertwines the two deformed differentials
on the full reduced braid cube. -/
theorem changeCube_intertwines (v : Vector (State word)) :
    changeCube (extendWith deformedRule v) = extendWith idempotentRule (changeCube v) := by
  rw [changeCube_matrix, extendWith_matrix, extendWith_matrix, changeCube_matrix,
    applyMatrix_comp, applyMatrix_comp]
  funext t
  apply sum_congr
  intro s _
  congr 1
  unfold totalCoefficient
  calc
    _ = sum (states word) (fun m => sum (List.finRange word.length) (fun i =>
        edgeCoefficient deformedRule i s m && cubeCoefficient m t)) := by
      apply sum_congr
      intro m _
      rw [sum_and_right]
    _ = sum (List.finRange word.length) (fun i => sum (states word) (fun m =>
        cubeCoefficient s m && edgeCoefficient idempotentRule i m t)) := by
      rw [sum_swap]
      exact sum_congr fun i _ => intertwine_entry i s t
    _ = _ := by
      rw [sum_swap]
      apply sum_congr
      intro m _
      rw [sum_and_left]

end Jones.Khovanov.BarNatanBasisChange
