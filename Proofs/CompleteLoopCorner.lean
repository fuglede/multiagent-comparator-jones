import Proofs.CornerLoopMergePattern
import Proofs.CornerConflictCovers

/-! Switching every crossing of a complete all-loop corner makes exactly one merge. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube ComponentGraph
open scoped Classical

/-- A corner of a knot whose state-graph edges are all loops has one
smoothing circle, by connectedness of the state graph. -/
theorem corner_circleCount_eq_one_of_all_loops (b : Braid) (knot : IsKnot b) (base : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    componentCount (cornerRows b.word base) = 1 := by
  have edgeEq (e : Edge) (mem : e ∈ reducedCornerEdges b.word base) : e.1 = e.2 := by
    rw [reducedCornerEdges, List.mem_eraseDups] at mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    have loop := allLoops i
    unfold CornerLoop at loop
    unfold orderEdge
    split
    · exact loop
    · exact loop.symm
  have equalOfPath {x y : Vertex} (path : Connected (reducedCornerEdges b.word base) x y) : x = y := by
    induction path with
    | refl => rfl
    | edge mem => exact edgeEq (_, _) mem
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
  rw [← cornerGraphVertices_length]
  cases vertices : cornerGraphVertices b.word base with
  | nil =>
    have count := cornerGraphVertices_length b.word base
    rw [vertices] at count
    have positive := componentCount_positive (cornerRows b.word base)
    simp at count
    omega
  | cons x xs =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have first : x ∈ cornerGraphVertices b.word base := by simp [vertices]
      have second : y ∈ cornerGraphVertices b.word base := by simp [vertices]
      have equal := equalOfPath (reducedCornerGraph_connected b knot base first second)
      have nd := cornerGraphVertices_nodup b.word base
      rw [vertices] at nd
      exact False.elim ((List.nodup_cons.mp nd).1 (by simp [equal]))

theorem all_loops_side_partition (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i) :
    (cornerLoopSide b base side ++ cornerLoopSide b base (!side)).Perm
      (List.finRange b.word.length) := by
  have keepAll : (List.finRange b.word.length).filter (fun i => decide (CornerLoop b base i)) =
      List.finRange b.word.length := List.filter_eq_self.mpr fun i _ => decide_eq_true (allLoops i)
  simpa only [keepAll] using sides_perm b base side

private theorem same_side_selection_has_no_conflict {b : Braid} {base side : Bool}
    {left : List (Fin b.word.length)}
    (tags : ∀ i ∈ left, crossingTag b base i = side) {i j : Fin b.word.length}
    (hi : i ∈ left) (hj : j ∈ left) : ¬ CornerLoopConflict b base i j :=
  fun conflict => cornerLoopConflict_different_tags conflict ((tags i hi).trans (tags j hj).symm)

private theorem complete_selection_conflicts {b : Braid} {base side : Bool}
    {left right : List (Fin b.word.length)}
    (leftTag : ∀ i ∈ left, crossingTag b base i = side)
    (rightTag : ∀ j ∈ right, crossingTag b base j = !side)
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    LoopConflictsCompleteBetweenNonisolated b base (left ++ right) ∧
      ((∃ i ∈ left ++ right, ∃ j ∈ left ++ right, CornerLoopConflict b base i j) ↔
        left ≠ [] ∧ right ≠ []) := by
  constructor
  · intro i hi j hj distinct _ _
    rcases List.mem_append.mp hi with iL | iR <;> rcases List.mem_append.mp hj with jL | jR
    · exact (distinct ((leftTag i iL).trans (leftTag j jL).symm)).elim
    · exact complete i iL j jR
    · exact (cornerLoopConflict_symm b base j i).mp (complete j jL i iR)
    · exact (distinct ((rightTag i iR).trans (rightTag j jR).symm)).elim
  · constructor
    · rintro ⟨i, hi, j, hj, conflict⟩
      rcases List.mem_append.mp hi with iL | iR <;> rcases List.mem_append.mp hj with jL | jR
      · exact (same_side_selection_has_no_conflict leftTag iL jL conflict).elim
      · exact ⟨List.ne_nil_of_mem iL, List.ne_nil_of_mem jR⟩
      · exact ⟨List.ne_nil_of_mem jL, List.ne_nil_of_mem iR⟩
      · exact (same_side_selection_has_no_conflict rightTag iR jR conflict).elim
    · rintro ⟨someLeft, someRight⟩
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil left someLeft
      obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil right someRight
      exact ⟨i, List.mem_append_left _ hi, j, List.mem_append_right _ hj, complete i hi j hj⟩

theorem circleCount_add_two_of_complete_selection (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j) :
    componentCount (rows b.word (switchedCode base (left ++ right))) + 2 =
      componentCount (cornerRows b.word base) + (left ++ right).length := by
  have graph := complete_selection_conflicts (fun i hi => (leftSide i hi).2) (fun j hj => (rightSide j hj).2) complete
  have loops : ∀ i ∈ left ++ right, CornerLoop b base i := fun i hi =>
    (List.mem_append.mp hi).elim (fun h => (leftSide i h).1) (fun h => (rightSide i h).1)
  exact (cornerSingleMerge_iff_count b base _ nd).mp
    ((corner_loops_single_merge_iff_complete b base _ nd loops).mpr
      ⟨graph.2.mpr ⟨leftNonempty, rightNonempty⟩, graph.1⟩)

theorem corner_second_weight_of_complete_selection (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j)
    (oneCircle : componentCount (cornerRows b.word base) = 1) :
    cornerSecondWeight b base (left ++ right) = paritySign ((left ++ right).length : Int) *
      (if left ≠ [] ∧ right ≠ [] then 1 else ((left ++ right).length : Int)) := by
  have graph := complete_selection_conflicts (fun i hi => (leftSide i hi).2) (fun j hj => (rightSide j hj).2) complete
  have loops : ∀ i ∈ left ++ right, CornerLoop b base i := fun i hi =>
    (List.mem_append.mp hi).elim (fun h => (leftSide i h).1) (fun h => (rightSide i h).1)
  rw [corner_second_weight_of_corner_loops b base _ nd loops]
  simp only [graph.1, graph.2, oneCircle, Nat.sub_self, Int.natCast_zero, Int.zero_add, ite_true]

theorem opposite_circleCount_add_two_of_complete_all_loops (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ [])
    (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) :
    componentCount (cornerRows b.word (!base)) + 2 =
      componentCount (cornerRows b.word base) + b.word.length := by
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  have perm : (left ++ right).Perm (List.finRange b.word.length) := all_loops_side_partition b base side allLoops
  have nd : (left ++ right).Nodup := perm.nodup_iff.mpr (List.nodup_finRange _)
  have count := circleCount_add_two_of_complete_selection b base side left right nd
    (fun _ hi => mem_cornerLoopSide.mp hi) (fun _ hj => mem_cornerLoopSide.mp hj)
    leftNonempty rightNonempty complete
  have length : (left ++ right).length = b.word.length := by
    simpa using perm.length_eq
  have allSwitched : switchedCode base (left ++ right) = fun _ => !base := by
    funext i
    rw [switchedCode, ite_eq_left (perm.mem_iff.mpr (List.mem_finRange i))]
  simpa only [length, allSwitched, cornerRows] using count

/-- An opposite-corner crossing is a loop exactly when it was alone on its original side. -/
theorem opposite_loop_iff_singleton_side_of_complete_all_loops (b : Braid) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ [])
    (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) (i : Fin b.word.length) :
    CornerLoop b (!base) i ↔
      (cornerLoopSide b base side).erase i = [] ∨ (cornerLoopSide b base (!side)).erase i = [] := by
  let left := (cornerLoopSide b base side).erase i
  let right := (cornerLoopSide b base (!side)).erase i
  change CornerLoop b (!base) i ↔ left = [] ∨ right = []
  have partition := all_loops_side_partition b base side allLoops
  have fullDistinct := partition.nodup_iff.mpr (List.nodup_finRange _)
  have leftDistinct := (List.nodup_append.mp fullDistinct).1
  have rightDistinct := (List.nodup_append.mp fullDistinct).2.1
  have erased : left ++ right = (cornerLoopSide b base side ++ cornerLoopSide b base (!side)).erase i := by
    simp only [left, right, leftDistinct.erase_eq_filter, rightDistinct.erase_eq_filter,
      fullDistinct.erase_eq_filter, List.filter_append]
  have nd : (left ++ right).Nodup := erased ▸ fullDistinct.erase i
  have picked (j : Fin b.word.length) : j ∈ left ++ right ↔ j ≠ i := by
    rw [erased, fullDistinct.erase_eq_filter, List.mem_filter, partition.mem_iff]
    simp
  have switchAllBut : switchedCode base (left ++ right) = toggle (fun _ => !base) i := by
    funext j
    by_cases same : j = i <;> cases base <;> simp [switchedCode, picked, toggle, same]
  have length : (left ++ right).length + 1 = b.word.length := by
    rw [erased, List.length_erase_of_mem (partition.mem_iff.mpr (List.mem_finRange i)),
      partition.length_eq, List.length_finRange]
    have := i.isLt
    omega
  have opposite := opposite_circleCount_add_two_of_complete_all_loops b base side
    allLoops leftNonempty rightNonempty complete
  have split := (toggle_splits_iff b.word (fun _ => !base) i).trans (cornerLoop_iff_tails b (!base) i).symm
  rw [← split, ← switchAllBut]
  change componentCount (cornerRows b.word (!base)) + 1 =
    componentCount (rows b.word (switchedCode base (left ++ right))) ↔ left = [] ∨ right = []
  have memLeft (j) (hj : j ∈ left) := List.mem_of_mem_erase hj
  have memRight (j) (hj : j ∈ right) := List.mem_of_mem_erase hj
  have leftSide (j) (hj : j ∈ left) := mem_cornerLoopSide.mp (memLeft j hj)
  have rightSide (j) (hj : j ∈ right) := mem_cornerLoopSide.mp (memRight j hj)
  by_cases noLeft : left = []
  · have count := corner_same_side_loops_split b base right (List.nodup_append.mp nd).2.1
      (!side) (fun j hj => (rightSide j hj).2) (fun j hj => (rightSide j hj).1)
    rw [noLeft, List.nil_append] at length ⊢
    simp only [true_or, iff_true]
    omega
  by_cases noRight : right = []
  · have count := corner_same_side_loops_split b base left (List.nodup_append.mp nd).1
      side (fun j hj => (leftSide j hj).2) (fun j hj => (leftSide j hj).1)
    rw [noRight, List.append_nil] at length ⊢
    simp only [or_true, iff_true]
    omega
  have count := circleCount_add_two_of_complete_selection b base side left right nd leftSide rightSide
    noLeft noRight (fun j hj k hk => complete j (memLeft j hj) k (memRight k hk))
  simp only [noLeft, noRight, or_false, iff_false]
  omega

theorem opposite_circleCount_of_complete_all_loops_of_knot (b : Braid) (knot : IsKnot b)
    (base side : Bool) (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ [])
    (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) :
    componentCount (cornerRows b.word (!base)) = b.word.length - 1 := by
  have count := opposite_circleCount_add_two_of_complete_all_loops b base side
    allLoops leftNonempty rightNonempty complete
  rw [corner_circleCount_eq_one_of_all_loops b knot base allLoops] at count
  omega

theorem raw_quantum_width_of_complete_all_loops_of_knot (b : Braid) (knot : IsKnot b)
    (base side : Bool) (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ [])
    (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) :
    upperDegree b - lowerDegree b = 2 * ((b.word.length : Int) - 1) := by
  have current := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  have opposite := opposite_circleCount_add_two_of_complete_all_loops b base side
    allLoops leftNonempty rightNonempty complete
  have positive := componentCount_positive (cornerRows b.word (!base))
  cases base <;>
    simp only [Bool.not_false, Bool.not_true, cornerRows] at current opposite positive <;>
    simp only [upperDegree, lowerDegree, freeCircles_const_code, quantumShift, homologicalDegree] <;>
    omega

end Jones.Khovanov.Adequacy
