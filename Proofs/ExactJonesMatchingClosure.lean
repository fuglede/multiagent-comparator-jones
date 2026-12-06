import Proofs.ExactJonesMatchingDiagram

/-! Count the closed components by the exact evaluator's label merges. -/

namespace Jones.ExactEvaluator

open BoundaryMatchingTransfer ComponentFrontier ComponentGraph

@[simp] theorem matchingLabels_size (m : Matching) : (matchingLabels m).size = m.size := by
  simp [matchingLabels]

private theorem matchingLabels_get (m : Matching) (i : Nat) (hi : i < m.size) :
    (matchingLabels m)[i]! = pairLabel m i := by
  unfold matchingLabels pairLabel
  rw [getElem!_pos _ _ (by simpa using hi),Array.getElem_mapIdx,getElem!_pos m i hi]

@[simp] theorem mergeClosureColumn_size (n : Nat) (labels : Array Nat) (i : Nat) :
    (mergeClosureColumn n labels i).size = labels.size := by
  by_cases eq : labels[i]! = labels[n+i]! <;> simp [mergeClosureColumn,eq]

private theorem mergeClosureColumn_get (n : Nat) (labels : Array Nat) (i j : Nat)
    (hj : j < labels.size) :
    (mergeClosureColumn n labels i)[j]! = if labels[j]! = labels[n+i]! then labels[i]! else labels[j]! := by
  by_cases eq : labels[i]! = labels[n+i]!
  · simp [mergeClosureColumn,eq]
  · rw [getElem!_pos _ _ (by simpa using hj)]
    simp only [mergeClosureColumn,eq,ite_false,Array.getElem_map,getElem!_pos labels j hj]

private def vertexLabel (n : Nat) (labels : Array Nat) (v : Vertex) : Nat :=
  labels[matchingIndex n v]!

private theorem partition_with_labels (a : LabelPartition vs f cs) (agree : ∀ v ∈ vs, f v = g v) :
    LabelPartition vs g cs := by
  refine ⟨a.vertices,a.nonempty,?_⟩
  intro x hx y hy
  rw [← agree x hx,← agree y hy]
  exact a.together x hx y hy

private theorem closureFold_partition (r n : Nat) (hr : 0 < r) (cols : List Nat)
    (bounded : ∀ i ∈ cols, i < n) (labels : Array Nat) (sz : labels.size = 2*n)
    (cs : List (List Vertex)) (start : LabelPartition (matchingVertices n r) (vertexLabel n labels) cs) :
    let closed := (cols.map fun i => ((r,i),(0,i))).foldl joinComponents cs
    let merged := cols.foldl (mergeClosureColumn n) labels
    merged.size = 2*n ∧ LabelPartition (matchingVertices n r) (vertexLabel n merged) closed := by
  induction cols generalizing labels cs with
  | nil => exact ⟨sz,start⟩
  | cons i cols ih =>
    have bounds := mem_matchingVertices n r i (bounded i List.mem_cons_self)
    have join := start.join ((0,i),(r,i)) bounds.1 bounds.2
    have flip : joinComponents cs ((0,i),(r,i)) = joinComponents cs ((r,i),(0,i)) := by
      simp only [joinComponents,Bool.or_comm]
    rw [flip] at join
    have next : LabelPartition (matchingVertices n r) (vertexLabel n (mergeClosureColumn n labels i))
        (joinComponents cs ((r,i),(0,i))) := by
      apply partition_with_labels join
      intro v hv
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      have jbound := List.mem_range.mp hj
      simp only [vertexLabel,mergeLabel,matchingIndex_vertex hr]
      simp only [matchingIndex,Nat.ne_of_gt hr,ite_true,ite_false]
      exact (mergeClosureColumn_get n labels i j (sz ▸ jbound)).symm
    exact ih (fun j hj => bounded j (List.mem_cons_of_mem _ hj)) _
      (by rw [mergeClosureColumn_size,sz]) _ next

private theorem labelList (n r : Nat) (hr : 0 < r) (labels : Array Nat) (sz : labels.size = 2*n) :
    (matchingVertices n r).map (vertexLabel n labels) = labels.toList := by
  simp only [matchingVertices,List.map_map,Function.comp_def,vertexLabel,matchingIndex_vertex hr]
  apply List.ext_getElem (by simp [sz])
  intro i hi hj
  rw [List.getElem_map,List.getElem_range,Array.getElem_toList,getElem!_pos _ _ (by simpa using hj)]

/-- The array label sweep counts exactly the circles in the closed matching diagram. -/
theorem closureCircles_correct (h : MatchingValid (n+1) m) (hr : 0 < r) :
    closureCircles m (n+1) = ((closeEdges n r).foldl joinComponents (boundary r (matchingDiagram (n+1) m))).length := by
  have start := partition_with_labels (matchingDiagram_partition h hr)
    (g := vertexLabel (n+1) (matchingLabels m)) (by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      simp only [Function.comp_apply,vertexLabel,matchingIndex_vertex hr]
      exact (matchingLabels_get m i (h.size_eq ▸ List.mem_range.mp hi)).symm)
  obtain ⟨sz,closed⟩ := closureFold_partition r (n+1) hr (List.range (n+1))
    (fun _ => List.mem_range.mp) (matchingLabels m) (by rw [matchingLabels_size,h.size_eq]) _ start
  have count := closed.length_eq (matchingVertices_nodup (n+1) r hr)
  rw [labelList _ _ hr _ sz] at count
  exact count.symm

theorem closureCircles_identity (n : Nat) : closureCircles (identityMatching n) n = n := by
  let labels := matchingLabels (identityMatching n)
  have get (i : Nat) (hi : i < 2*n) : labels[i]! = if i < n then i else i-n := by
    rw [matchingLabels_get _ _ (by simpa using hi),pairLabel,identityMatching_get n i hi]
    split
    · exact Nat.min_eq_left (by omega)
    · exact Nat.min_eq_right (by omega)
  have stable (cols : List Nat) (bounds : ∀ i ∈ cols, i < n) :
      cols.foldl (mergeClosureColumn n) labels = labels := by
    induction cols with
    | nil => rfl
    | cons i cols ih =>
      have hi := bounds i List.mem_cons_self
      have jbound : ¬ n+i < n := by omega
      have same : labels[i]! = labels[n+i]! := by rw [get i (by omega),get (n+i) (by omega)]; simp [hi,jbound]
      rw [List.foldl_cons,show mergeClosureColumn n labels i = labels by simp [mergeClosureColumn,same]]
      exact ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj))
  have sz : labels.size = 2*n := by simp [labels]
  have list : labels.toList = List.range n ++ List.range n := by
    rw [← labelList n 1 (by decide) labels sz]
    have top (i : Nat) (hi : i ∈ List.range n) : labels[i]! = i := by
      have hi := List.mem_range.mp hi
      rw [get i (by omega),ite_eq_left hi]
    have bottom (i : Nat) (hi : i ∈ List.range n) : labels[n+i]! = i := by
      have hi := List.mem_range.mp hi
      have jbound : ¬ n+i < n := by omega
      rw [get (n+i) (by omega),ite_eq_right jbound]
      omega
    have twice : 2*n = n+n := by omega
    simp only [matchingVertices,List.map_map,Function.comp_def,vertexLabel,
      matchingIndex_vertex (by decide : 0 < 1),twice,List.range_add,List.map_append]
    rw [show (List.range n).map (fun i => labels[i]!) = List.range n from ((List.map_inj_left.mpr top).trans (List.map_id _)),
      show (List.range n).map (fun i => labels[n+i]!) = List.range n from ((List.map_inj_left.mpr bottom).trans (List.map_id _))]
  have roots : ((List.range n ++ List.range n).eraseDups).Perm (List.range n) := by
    apply (List.perm_ext_iff_of_nodup (SparseLaurent.nodup_eraseDups _) List.nodup_range).mpr
    simp
  change ((List.range n).foldl (mergeClosureColumn n) labels).toList.eraseDups.length = n
  rw [stable _ (fun _ => List.mem_range.mp),list,roots.length_eq,List.length_range]

/-- A nonempty boundary has at least one circle after closure. -/
theorem closureCircles_positive (h : MatchingValid n m) (hn : 0 < n) : 0 < closureCircles m n := by
  let labels := (List.range n).foldl (mergeClosureColumn n) (matchingLabels m)
  have size_invariant (cols : List Nat) (start : Array Nat) :
      (cols.foldl (mergeClosureColumn n) start).size = start.size := by
    induction cols generalizing start with
    | nil => rfl
    | cons i cols ih => rw [List.foldl_cons,ih,mergeClosureColumn_size]
  have sz : labels.size = 2*n := by rw [size_invariant,matchingLabels_size,h.size_eq]
  have nonempty : 0 < labels.size := by omega
  have present := List.mem_eraseDups.mpr (Array.getElem_mem_toList nonempty)
  exact List.length_pos_iff.mpr (fun empty => List.not_mem_nil (empty ▸ present))

end Jones.ExactEvaluator
