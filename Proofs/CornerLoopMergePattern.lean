import Proofs.CornerFourSwitches

/-! Read the one-merge and two-merge thresholds on selections of corner loops. -/

namespace Jones.Khovanov.Adequacy

open ConcreteCube ResolutionComponents
open scoped Classical

private theorem switched_lower_bound (b : Braid) (initial : Fin b.word.length → Bool)
    (chosen : List (Fin b.word.length)) :
    componentCount (rows b.word initial) ≤
      componentCount (rows b.word (switchedCodeFrom initial chosen)) + chosen.length := by
  have reverse : switchedCodeFrom (switchedCodeFrom initial chosen) chosen = initial := by
    funext i
    by_cases keep : i ∈ chosen <;> simp [switchedCodeFrom, keep]
  have bound := extra_switches_bound_from b.word (switchedCodeFrom initial chosen) [] chosen
  simpa only [List.append_nil, switchedFrom_nil, reverse] using bound

private theorem deficit_bounded_by_remaining (b : Braid) (base : Bool)
    {chosen first rest : List (Fin b.word.length)} (nd : chosen.Nodup)
    (order : chosen.Perm (rest ++ first)) (firstMax : MaximalSwitches b base first) :
    componentCount (cornerRows b.word base) + chosen.length ≤
      componentCount (rows b.word (switchedCode base chosen)) + 2 * rest.length := by
  have chosenLength := order.length_eq
  rw [List.length_append] at chosenLength
  have codes : switchedCode base chosen = switchedCodeFrom (switchedCode base first) rest :=
    (switchedFrom_of_perm (fun _ => base) order).trans (switchedFrom_append _ rest first (order.nodup_iff.mp nd))
  have bound := switched_lower_bound b (switchedCode base first) rest
  rw [codes]
  unfold MaximalSwitches at firstMax
  omega

private theorem two_merge_witness_balanced (b : Braid) (base : Bool)
    (witness : List (Fin b.word.length)) (nd : witness.Nodup) (small : witness.length ≤ 4)
    (twoMerges : componentCount (rows b.word (switchedCode base witness)) + 4 =
      componentCount (cornerRows b.word base) + witness.length)
    (loops : ∀ i ∈ witness, CornerLoop b base i) :
    ∃ i j u v : Fin b.word.length, witness.Perm [i,j,u,v] ∧ crossingTag b base i = crossingTag b base j := by
  let right := witness.filter (crossingTag b base)
  let left := witness.filter (fun i => !crossingTag b base i)
  have part : (right ++ left).Perm witness := List.filter_append_perm (crossingTag b base) witness
  have length := part.length_eq
  rw [List.length_append] at length
  have firstMax : MaximalSwitches b base right :=
    corner_same_side_loops_split b base right (nd.filter _) true
      (fun i hi => (List.mem_filter.mp hi).2) (fun i hi => loops i (List.mem_filter.mp hi).1)
  have secondMax : MaximalSwitches b base left :=
    corner_same_side_loops_split b base left (nd.filter _) false
      (fun i hi => by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hi).2) (fun i hi => loops i (List.mem_filter.mp hi).1)
  have leftBound := deficit_bounded_by_remaining b base nd ((List.perm_append_comm.trans part).symm) firstMax
  have rightBound := deficit_bounded_by_remaining b base nd part.symm secondMax
  have lenR : right.length = 2 := by omega
  have lenL : left.length = 2 := by omega
  obtain ⟨i,j,rEq⟩ : ∃ i j, right = [i,j] := ⟨_,_,List.eq_getElem_of_length_eq_two right lenR⟩
  obtain ⟨u,v,lEq⟩ : ∃ u v, left = [u,v] := ⟨_,_,List.eq_getElem_of_length_eq_two left lenL⟩
  have iTag : crossingTag b base i = true := (List.mem_filter.mp (show i ∈ right by simp [rEq])).2
  have jTag : crossingTag b base j = true := (List.mem_filter.mp (show j ∈ right by simp [rEq])).2
  rw [rEq,lEq] at part
  exact ⟨i,j,u,v,part.symm,iTag.trans jTag.symm⟩

/-- A nonzero two-by-two minor of the bipartite graph induced by the
chosen loop switches. -/
def HasNonzeroConflictMinor (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) : Prop :=
  ∃ i j u v : Fin b.word.length, let support := [i,j,u,v]
    support ⊆ chosen ∧ support.Nodup ∧ crossingTag b base i = crossingTag b base j ∧
      cornerConflictMinor b base i j u v = true

/-- Among selections consisting only of corner loops, the threshold of
two merges is detected by a nonzero conflict minor. -/
theorem corner_loops_two_merges_iff_nonzero_minor (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (loops : ∀ i ∈ chosen, CornerLoop b base i) :
    HasNonzeroConflictMinor b base chosen ↔
      componentCount (rows b.word (switchedCode base chosen)) + 4 ≤
        componentCount (cornerRows b.word base) + chosen.length := by
  have witnessIff := hasSmallMergeWitness_iff b (fun _ => base) chosen nd 2
  constructor
  · rintro ⟨i,j,u,v,subsets,distinct,tag,minor⟩
    let support := [i,j,u,v]
    let sub := chosen.filter (fun a => decide (a ∈ support))
    have perm : sub.Perm support := by
      apply (List.perm_ext_iff_of_nodup (nd.filter _) distinct).mpr
      intro a
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨And.right, fun h => ⟨subsets h,h⟩⟩
    have count := (corner_four_switches_two_merges_iff b base distinct
      (fun a h => loops a (subsets h)) tag).mpr minor
    apply witnessIff.mp
    refine ⟨sub, List.filter_sublist, by rw [perm.length_eq]; simp [support], ?_⟩
    rw [switchedFrom_of_perm (fun _ => base) perm, perm.length_eq]
    change componentCount (rows b.word (switchedCode base support)) + 4 =
      componentCount (cornerRows b.word base) + 4
    rw [count]
  · intro deficit
    obtain ⟨sub,inChosen,size,twoMerges⟩ := witnessIff.mpr deficit
    have subNd := inChosen.nodup nd
    have subLoops (a : Fin b.word.length) (h : a ∈ sub) := loops a (inChosen.subset h)
    obtain ⟨i,j,u,v,perm,tag⟩ := two_merge_witness_balanced b base sub subNd size twoMerges subLoops
    have fourNd := perm.nodup_iff.mp subNd
    have selected : [i,j,u,v] ⊆ chosen := fun _ h => inChosen.subset (perm.mem_iff.mpr h)
    have loss := twoMerges
    rw [switchedFrom_of_perm (fun _ => base) perm, perm.length_eq] at loss
    change componentCount (rows b.word (switchedCode base [i,j,u,v])) + 4 =
      componentCount (cornerRows b.word base) + 4 at loss
    have minor := (corner_four_switches_two_merges_iff b base fourNd (fun a h => loops a (selected h)) tag).mp (by omega)
    exact ⟨i,j,u,v,selected,fourNd,tag,minor⟩

/-- All opposite-side vertices incident to a conflict are joined to
one another across the two sides. Isolated vertices impose no condition. -/
def LoopConflictsCompleteBetweenNonisolated (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) : Prop :=
  ∀ i ∈ chosen, ∀ j ∈ chosen, crossingTag b base i ≠ crossingTag b base j →
    (∃ u ∈ chosen, CornerLoopConflict b base i u) →
    (∃ v ∈ chosen, CornerLoopConflict b base j v) → CornerLoopConflict b base i j

private theorem same_bool_of_ne_same {a b c : Bool} (one : a ≠ c) (two : b ≠ c) : a = b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- A bipartite loop conflict graph has no nonzero two-by-two minor
exactly when its nonisolated vertices form a complete bipartite graph. -/
theorem no_nonzero_conflict_minor_iff_complete (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) :
    ¬ HasNonzeroConflictMinor b base chosen ↔ LoopConflictsCompleteBetweenNonisolated b base chosen := by
  constructor
  · intro absent i hi j hj sides
    rintro ⟨u,hu,iu⟩ ⟨v,hv,jv⟩
    apply Classical.byContradiction
    intro missing
    have ji := cornerLoopConflict_different_tags iu
    have jvSl := cornerLoopConflict_different_tags jv
    have vi : crossingTag b base v = crossingTag b base i := same_bool_of_ne_same jvSl.symm sides
    have oppositeU : crossingTag b base v ≠ crossingTag b base u := fun h => ji (vi.symm.trans h)
    have iv : i ≠ v := by
      intro eq
      exact missing ((cornerLoopConflict_symm b base j i).mp (eq ▸ jv))
    have uj : u ≠ j := fun eq => missing (eq ▸ iu)
    have vj := (cornerLoopConflict_symm b base j v).mp jv
    have minor : cornerConflictMinor b base i v u j = true := by simp [cornerConflictMinor, iu, vj, missing]
    have nd : ([i,v,u,j] : List (Fin b.word.length)).Nodup := by
      simp [iv, iu.2.2.1, vj.2.2.1, uj, show i ≠ j from fun h => sides (congrArg (crossingTag b base) h),
        show v ≠ u from fun h => oppositeU (congrArg (crossingTag b base) h)]
    have subset : [i,v,u,j] ⊆ chosen := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl <;> assumption
    exact absent ⟨i,v,u,j,subset,nd,vi.symm,minor⟩
  · intro complete
    rintro ⟨i,j,u,v,subset,_,sameTag,minor⟩
    have hi : i ∈ chosen := subset (by simp)
    have hj : j ∈ chosen := subset (by simp)
    have hu : u ∈ chosen := subset (by simp)
    have hv : v ∈ chosen := subset (by simp)
    have otherDiagonal {p q : Fin b.word.length} (hp : p ∈ chosen) (hq : q ∈ chosen)
        (ip : CornerLoopConflict b base i p) (jq : CornerLoopConflict b base j q) :
        CornerLoopConflict b base i q ∧ CornerLoopConflict b base j p := by
      have iOppQ : crossingTag b base i ≠ crossingTag b base q :=
        fun h => cornerLoopConflict_different_tags jq (sameTag.symm.trans h)
      have jOppP : crossingTag b base j ≠ crossingTag b base p :=
        fun h => cornerLoopConflict_different_tags ip (sameTag.trans h)
      exact ⟨complete i hi q hq iOppQ ⟨p,hp,ip⟩ ⟨j,hj,(cornerLoopConflict_symm b base j q).mp jq⟩,
        complete j hj p hp jOppP ⟨q,hq,jq⟩ ⟨i,hi,(cornerLoopConflict_symm b base i p).mp ip⟩⟩
    have diagonal : (CornerLoopConflict b base i u ∧ CornerLoopConflict b base j v) ↔
        (CornerLoopConflict b base i v ∧ CornerLoopConflict b base j u) :=
      ⟨fun h => otherDiagonal hu hv h.1 h.2, fun h => otherDiagonal hv hu h.1 h.2⟩
    have eq : (decide (CornerLoopConflict b base i u) && decide (CornerLoopConflict b base j v)) =
        (decide (CornerLoopConflict b base i v) && decide (CornerLoopConflict b base j u)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact diagonal
    unfold cornerConflictMinor at minor
    rw [eq, Bool.xor_self] at minor
    contradiction

private theorem conflict_exists_iff_not_independent (b : Braid) (base : Bool) (chosen : List (Fin b.word.length))
    (loops : ∀ i ∈ chosen, CornerLoop b base i) :
    (∃ i ∈ chosen, ∃ j ∈ chosen, CornerLoopConflict b base i j) ↔ ¬ CornerIndependent b base chosen := by
  constructor
  · rintro ⟨i,hi,j,hj,_,_,ne,bad⟩ ind
    exact bad (ind.2 i hi j hj ne)
  · intro absent
    apply Classical.byContradiction
    intro noEdge
    apply absent
    refine ⟨loops, fun i hi j hj ne => ?_⟩
    apply Classical.byContradiction
    intro incompatible
    exact noEdge ⟨i,hi,j,hj,loops i hi,loops j hj,ne,incompatible⟩

/-- A selection of corner loops has exactly one merge if and only if
its conflict graph has a nonempty complete bipartite part and isolated
vertices. -/
theorem corner_loops_single_merge_iff_complete (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (loops : ∀ i ∈ chosen, CornerLoop b base i) :
    CornerSingleMerge b base chosen ↔
      (∃ i ∈ chosen, ∃ j ∈ chosen, CornerLoopConflict b base i j) ∧
        LoopConflictsCompleteBetweenNonisolated b base chosen := by
  rw [cornerSingleMerge_iff_count b base chosen nd, conflict_exists_iff_not_independent b base chosen loops,
    ← no_nonzero_conflict_minor_iff_complete b base chosen, corner_loops_two_merges_iff_nonzero_minor b base chosen nd loops,
    ← maximal_switches_iff_independent nd]
  unfold MaximalSwitches
  obtain ⟨merges, count⟩ := switchedFrom_deficit_even b (fun _ => base) chosen nd
  change componentCount (rows b.word (switchedCode base chosen)) + 2 * merges =
    componentCount (cornerRows b.word base) + chosen.length at count
  omega

/-- For an all-loop selection, its signed contribution to the second
raw coefficient is determined by the induced loop conflict graph. -/
theorem corner_second_weight_of_corner_loops (b : Braid) (base : Bool)
    (chosen : List (Fin b.word.length)) (nd : chosen.Nodup) (loops : ∀ i ∈ chosen, CornerLoop b base i) :
    cornerSecondWeight b base chosen = paritySign (chosen.length : Int) *
      (if ∃ i ∈ chosen, ∃ j ∈ chosen, CornerLoopConflict b base i j then
        if LoopConflictsCompleteBetweenNonisolated b base chosen then 1 else 0
      else ((componentCount (cornerRows b.word base) - 1 : Nat) : Int) + (chosen.length : Int)) := by
  have edgeIff := conflict_exists_iff_not_independent b base chosen loops
  by_cases edges : ∃ i ∈ chosen, ∃ j ∈ chosen, CornerLoopConflict b base i j
  · unfold cornerSecondWeight
    rw [ite_eq_right (edgeIff.mp edges), ite_eq_left edges,
      corner_loops_single_merge_iff_complete b base chosen nd loops]
    simp [edges]
  · have independent : CornerIndependent b base chosen := Classical.byContradiction (fun h => edges (edgeIff.mpr h))
    simp [cornerSecondWeight, independent, edges]

end Jones.Khovanov.Adequacy
