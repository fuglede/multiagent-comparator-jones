import Proofs.RibbonSameSideCount
import Proofs.AdequateRibbonDetection

/-!
# Extremal cancellation from same-side loops

The extremal corner coefficient only sees switches of loops. When all
those loops use one side, their contributions cancel in pairs.
-/

namespace Jones.Khovanov.Adequacy

open scoped Classical

open ConcreteCube ComponentGraph ResolutionComponents SmoothingOrientation
open RibbonGraph.SmoothingEmbedding (routed flippedRows flippedRows_length flippedRows_at saddleTag
  diagonalCorner same_side_loop_switch_count)

/-- A crossing incident twice to the same original smoothing circle. -/
def CornerLoop (b : Braid) (base : Bool) (i : Fin b.word.length) : Prop :=
  (cornerEdge b.word base i).1 = (cornerEdge b.word base i).2

def loopFlag (b : Braid) (base : Bool) (i : Fin b.word.length) : Bool :=
  (cornerEdge b.word base i).1 == (cornerEdge b.word base i).2

@[simp] theorem loopFlag_true (b : Braid) (base : Bool) (i : Fin b.word.length) :
    loopFlag b base i = true ↔ CornerLoop b base i := by
  simp [loopFlag,CornerLoop]

private theorem flippedRows_corner (b : Braid) (base : Bool) (chosen : List (Fin b.word.length)) :
    flippedRows (cornerOriented b base) (chosen.map (rowIndex b base)) =
      orientedRows b.word (switchedCode base chosen) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < b.word.length
  · let i : Fin b.word.length := ⟨k,hk⟩
    change (flippedRows (cornerOriented b base) (chosen.map (rowIndex b base)))[(rowIndex b base i).val]? =
      (orientedRows b.word (switchedCode base chosen))[i.val]?
    rw [flippedRows_at,rowAt_spec,cornerOriented_at]
    have contains : (chosen.map (rowIndex b base)).contains (rowIndex b base i) = chosen.contains i := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,List.mem_map]
      exact ⟨fun ⟨j,hj,eq⟩ => (rowIndex_injective b base eq) ▸ hj, fun hi => ⟨i,hi,rfl⟩⟩
    rw [contains]
    by_cases inList : i ∈ chosen
    · cases base <;> cases hs : b.word[i.val].sign <;> simp [atCrossing,switchedCode,hs,inList]
    · cases base <;> cases hs : b.word[i.val].sign <;> simp [atCrossing,switchedCode,hs,inList]
  · have length : (cornerOriented b base).length = b.word.length := orientedRows_length _ _
    rw [List.getElem?_eq_none (by simpa only [flippedRows_length,length] using Nat.le_of_not_gt hk),
      List.getElem?_eq_none (by simpa only [orientedRows_length] using Nat.le_of_not_gt hk)]

/-- A selection of loops in a single tag attains the largest possible
circle count from that many switches. -/
theorem corner_same_side_loops_split (b : Braid) (base : Bool) (chosen : List (Fin b.word.length))
    (distinct : chosen.Nodup) (tag : Bool) (same : ∀ i ∈ chosen, crossingTag b base i = tag)
    (loops : ∀ i ∈ chosen, CornerLoop b base i) :
    componentCount (rows b.word (switchedCode base chosen)) =
      componentCount (cornerRows b.word base) + chosen.length := by
  let rs := cornerOriented b base
  let pick := chosen.map (rowIndex b base)
  have matched : pick.Nodup := List.pairwise_map.mpr (distinct.imp
    (fun ne eq => ne (rowIndex_injective b base eq)))
  have oneSide (r : Fin rs.length) (hr : r ∈ pick) : saddleTag rs r = tag := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    change saddleTag (cornerOriented b base) (rowIndex b base i) = tag
    simpa [saddleTag,cornerOriented_at,crossingTag,atCrossing] using same i hi
  have self (r : Fin rs.length) (hr : r ∈ pick) :
      Connected (closedEdges (routed rs)) (diagonalCorner rs r false) (diagonalCorner rs r true) := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact (diagonal_rel b base i i false true).mpr (loops i hi)
  have count := same_side_loop_switch_count rs matched tag oneSide self
  change componentCount (routed (flippedRows (cornerOriented b base) (chosen.map (rowIndex b base)))) =
    componentCount (cornerRows b.word base) + (chosen.map (rowIndex b base)).length at count
  rw [flippedRows_corner,List.length_map] at count
  exact count

private theorem nonloop_switch_bound (b : Braid) (base : Bool) (chosen : List (Fin b.word.length))
    {i : Fin b.word.length} (mem : i ∈ chosen) (nonloop : ¬ CornerLoop b base i) :
    componentCount (rows b.word (switchedCode base chosen)) + 2 ≤
      componentCount (cornerRows b.word base) + chosen.length := by
  have sep := fun path => nonloop ((corner_diagonal_connected_iff b.word base i).mp path)
  have single : switchedCode base [i] = toggle (fun _ => base) i := by
    funext j
    simp [switchedCode,toggle]
  have drop := (toggle_merges_iff b.word (fun _ => base) i).mpr sep
  rw [← single] at drop
  let rest := chosen.erase i
  have perm : chosen.Perm (rest ++ [i]) := (List.perm_cons_erase mem).trans
    (by simpa only [List.singleton_append] using (List.perm_append_comm (l₁ := [i]) (l₂ := rest)))
  have len := perm.length_eq
  have bound := extra_switches_bound b.word base [i] rest
  rw [switched_of_perm base perm]
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  change componentCount (rows b.word (switchedCode base [i])) + 1 = componentCount (cornerRows b.word base) at drop
  omega

/-- The state-sum endpoint associated to the chosen constant smoothing. -/
def cornerQuantum (b : Braid) (base : Bool) : Int := if base then upperDegree b else lowerDegree b

theorem corner_label_one (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool)
    (count : componentCount (rows b.word bits) =
      componentCount (cornerRows b.word base) + (selectedCrossings base bits).length) :
    labelCoefficient (componentCount (rows b.word bits) - 1)
      (cornerQuantum b base - quantumShift b.word (codeHeight bits)) = 1 := by
  rw [selectedCrossings_length] at count
  have height := codeHeight_le bits
  have old := componentCount_positive (cornerRows b.word base)
  have switched := componentCount_positive (rows b.word bits)
  let free := componentCount (rows b.word bits) - 1
  have degree : cornerQuantum b base - quantumShift b.word (codeHeight bits) =
      if base then (free : Int) else -(free : Int) := by
    cases base
    · simp only [cornerQuantum,Bool.false_eq_true,ite_false,lowerDegree,freeCircles_const_code,quantumShift,homologicalDegree]
      change componentCount (rows b.word bits) = componentCount (rows b.word (fun _ => false)) + codeHeight bits at count
      change 0 < componentCount (rows b.word (fun _ => false)) at old
      dsimp [free]
      omega
    · simp only [cornerQuantum,ite_true,upperDegree,freeCircles_const_code,quantumShift,homologicalDegree]
      change componentCount (rows b.word bits) =
        componentCount (rows b.word (fun _ => true)) + (b.word.length - codeHeight bits) at count
      change 0 < componentCount (rows b.word (fun _ => true)) at old
      dsimp [free]
      omega
  rw [degree]
  cases base
  · exact (labelCoefficient_endpoints free).1
  · exact (labelCoefficient_endpoints free).2

theorem corner_label_zero (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool)
    (deficit : componentCount (rows b.word bits) + 1 ≤
      componentCount (cornerRows b.word base) + (selectedCrossings base bits).length) :
    labelCoefficient (componentCount (rows b.word bits) - 1)
      (cornerQuantum b base - quantumShift b.word (codeHeight bits)) = 0 := by
  rw [selectedCrossings_length] at deficit
  have height := codeHeight_le bits
  have old := componentCount_positive (cornerRows b.word base)
  have switched := componentCount_positive (rows b.word bits)
  apply labelCoefficient_outside
  cases base
  · left
    simp only [cornerQuantum,Bool.false_eq_true,ite_false,lowerDegree,freeCircles_const_code,quantumShift,homologicalDegree]
    change componentCount (rows b.word bits) + 1 ≤ componentCount (rows b.word (fun _ => false)) + codeHeight bits at deficit
    change 0 < componentCount (rows b.word (fun _ => false)) at old
    omega
  · right
    simp only [cornerQuantum,ite_true,upperDegree,freeCircles_const_code,quantumShift,homologicalDegree]
    change componentCount (rows b.word bits) + 1 ≤
      componentCount (rows b.word (fun _ => true)) + (b.word.length - codeHeight bits) at deficit
    change 0 < componentCount (rows b.word (fun _ => true)) at old
    omega

private theorem corner_term_supported_on_loops (b : Braid) (base : Bool) (tag : Bool)
    (oneSide : ∀ i, CornerLoop b base i → crossingTag b base i = tag)
    (bits : Fin b.word.length → Bool) :
    cubeEulerTerm b.word (cornerQuantum b base) bits =
      cornerSign b base * classContribution true ((selectedCrossings base bits).map (loopFlag b base)) := by
  let chosen := selectedCrossings base bits
  have every :
      ((chosen.map (loopFlag b base)).all (· == true)) = true ↔ ∀ i ∈ chosen, CornerLoop b base i := by
    constructor
    · intro yes i mem
      have value := List.all_eq_true.mp yes _ (List.mem_map_of_mem mem)
      exact (loopFlag_true _ _ _).mp (by simpa using value)
    · intro good
      apply List.all_eq_true.mpr
      intro c mem
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      simpa using (loopFlag_true _ _ _).mpr (good i hi)
  unfold cubeEulerTerm classContribution
  rw [corner_term_sign]
  change cornerSign b base * paritySign (chosen.length : Int) *
      labelCoefficient (componentCount (rows b.word bits) - 1) (cornerQuantum b base - quantumShift b.word (codeHeight bits)) =
    cornerSign b base * (if (chosen.map (loopFlag b base)).all (· == true)
      then paritySign ((chosen.map (loopFlag b base)).length : Int) else 0)
  by_cases allLoops : ∀ i ∈ chosen, CornerLoop b base i
  · have nodup : chosen.Nodup := (List.nodup_finRange _).filter _
    have count := corner_same_side_loops_split b base chosen nodup tag (fun i mem => oneSide i (allLoops i mem)) allLoops
    rw [switchedCode_selectedCrossings] at count
    rw [corner_label_one b base bits count, ite_eq_left (every.mpr allLoops), List.length_map,Int.mul_one]
  · have witness : ∃ i ∈ chosen, ¬ CornerLoop b base i := by
      apply Classical.byContradiction
      intro absent
      apply allLoops
      intro i hi
      exact Classical.byContradiction (fun h => absent ⟨i,hi,h⟩)
    obtain ⟨i,hi,nonloop⟩ := witness
    have bound := nonloop_switch_bound b base chosen hi nonloop
    rw [switchedCode_selectedCrossings] at bound
    have deficit : componentCount (rows b.word bits) + 1 ≤
        componentCount (cornerRows b.word base) + (selectedCrossings base bits).length := by
      dsimp only [chosen] at bound
      omega
    rw [corner_label_zero b base bits deficit,
      ite_eq_right (fun test => allLoops (every.mp test)),Int.mul_zero,Int.mul_zero]

/-- At the raw extremal degree, only loop selections contribute.
If the loops lie on one side, their signed sum is zero whenever a
loop exists, and the empty selection contributes the corner sign otherwise. -/
theorem corner_endpoint_coefficient_of_same_side_loops (b : Braid) (base : Bool) (tag : Bool)
    (oneSide : ∀ i, CornerLoop b base i → crossingTag b base i = tag) :
    reducedChainEulerCoefficient b (cornerQuantum b base) =
      if ∃ i, CornerLoop b base i then 0 else cornerSign b base := by
  classical
  let entries := (List.finRange b.word.length).map (loopFlag b base)
  have size : entries.length = b.word.length := by simp [entries]
  rw [reducedEuler_sum_codes]
  have terms (c : {bits // bits ∈ choices b.word.length}) :
      cubeEulerTerm b.word (cornerQuantum b base) (codeOfChoice c) =
        cornerSign b base * classContribution true (chosenEntries base entries c.val) := by
    rw [corner_term_supported_on_loops b base tag oneSide]
    have mapCode : (List.finRange b.word.length).map (codeOfChoice c) = c.val := by
      rw [← ofFn_codeOfChoice c]
      simp only [List.finRange,List.map_ofFn,Function.comp_def]
    have same := chosenEntries_map base (List.finRange b.word.length) (loopFlag b base) (codeOfChoice c)
    rw [mapCode] at same
    rw [same]
    rfl
  have listed : (choices b.word.length).attach.map
      (fun c => cornerSign b base * classContribution true (chosenEntries base entries c.val)) =
        (choices b.word.length).map
          (fun flags => cornerSign b base * classContribution true (chosenEntries base entries flags)) :=
    List.attach_map_val (f := fun flags => cornerSign b base * classContribution true (chosenEntries base entries flags))
  rw [List.map_congr_left (fun c _ => terms c),listed,count_map_mul]
  have sum := sum_classContribution base true entries
  rw [size] at sum
  rw [sum]
  have iff : true ∈ entries ↔ ∃ i, CornerLoop b base i := by
    constructor
    · intro mem
      obtain ⟨i,_,value⟩ := List.mem_map.mp mem
      exact ⟨i,(loopFlag_true _ _ _).mp value⟩
    · rintro ⟨i,hi⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,(loopFlag_true _ _ _).mpr hi⟩
  by_cases h : ∃ i, CornerLoop b base i <;> simp [iff,h]

/-- With a same-side loop, unit Jones excludes the raw endpoint as its
surviving quantum degree. -/
theorem corner_endpoint_ne_zero_of_unit_of_same_side_loops (b : Braid) (base : Bool) (tag : Bool)
    (oneSide : ∀ i, CornerLoop b base i → crossingTag b base i = tag)
    (loop : ∃ i, CornerLoop b base i) (unit : jonesCoefficient b = oneCoefficient) :
    cornerQuantum b base ≠ 0 := by
  have endpoint := corner_endpoint_coefficient_of_same_side_loops b base tag oneSide
  rw [(jonesCoefficient_eq_one_iff b).mp unit, ite_eq_left loop] at endpoint
  intro zero
  simp [zero,oneCoefficient] at endpoint

theorem raw_count_bound (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool) :
    componentCount (rows b.word bits) ≤ componentCount (cornerRows b.word base) +
      (selectedCrossings base bits).length := by
  have bound := extra_switches_bound b.word base [] (selectedCrossings base bits)
  have empty : switchedCode (m := b.word.length) base [] = fun _ => base := by
    funext j
    simp [switchedCode]
  simpa only [List.append_nil,switchedCode_selectedCrossings,empty,cornerRows] using bound

/-- Each state has zero Euler contribution beyond the raw corner degree. -/
theorem cubeEulerTerm_zero_beyond_corner (b : Braid) (base : Bool) (q : Int)
    (bits : Fin b.word.length → Bool)
    (beyond : if base then cornerQuantum b base < q else q < cornerQuantum b base) :
    cubeEulerTerm b.word q bits = 0 := by
  have bound := raw_count_bound b base bits
  rw [selectedCrossings_length] at bound
  have height := codeHeight_le bits
  have old := componentCount_positive (cornerRows b.word base)
  have switched := componentCount_positive (rows b.word bits)
  unfold cubeEulerTerm
  suffices labelCoefficient (componentCount (rows b.word bits) - 1) (q - quantumShift b.word (codeHeight bits)) = 0 by
    rw [this,Int.mul_zero]
  apply labelCoefficient_outside
  cases base
  · left
    simp only [cornerQuantum,Bool.false_eq_true,ite_false,lowerDegree,freeCircles_const_code,
      quantumShift,homologicalDegree] at beyond
    simp only [quantumShift,homologicalDegree]
    change componentCount (rows b.word bits) ≤
      componentCount (rows b.word (fun _ => false)) + codeHeight bits at bound
    change 0 < componentCount (rows b.word (fun _ => false)) at old
    omega
  · right
    simp only [cornerQuantum,ite_true,upperDegree,freeCircles_const_code,quantumShift,homologicalDegree] at beyond
    simp only [quantumShift,homologicalDegree]
    change componentCount (rows b.word bits) ≤
      componentCount (rows b.word (fun _ => true)) + (b.word.length - codeHeight bits) at bound
    change 0 < componentCount (rows b.word (fun _ => true)) at old
    omega

/-- The raw corner degrees bound the Euler support, including for
corners that are not adequate. -/
theorem corner_euler_zero_beyond (b : Braid) (base : Bool) (q : Int)
    (beyond : if base then cornerQuantum b base < q else q < cornerQuantum b base) :
    reducedChainEulerCoefficient b q = 0 := by
  rw [reducedEuler_sum_codes]
  rw [List.map_congr_left (g := fun _ => (0 : Int)) (fun c _ => cubeEulerTerm_zero_beyond_corner b base q (codeOfChoice c) beyond)]
  simp [List.map_const',List.sum_replicate_int]

/-- Unit Jones with a same-side loop forces the corresponding raw
degree to lie strictly outside the unit polynomial's support. -/
theorem corner_endpoint_strict_of_unit_of_same_side_loops (b : Braid) (base : Bool) (tag : Bool)
    (oneSide : ∀ i, CornerLoop b base i → crossingTag b base i = tag)
    (loop : ∃ i, CornerLoop b base i) (unit : jonesCoefficient b = oneCoefficient) :
    if base then 0 < cornerQuantum b base else cornerQuantum b base < 0 := by
  have nonzero := corner_endpoint_ne_zero_of_unit_of_same_side_loops b base tag oneSide loop unit
  have notOutside : ¬ (if base then cornerQuantum b base < 0 else 0 < cornerQuantum b base) := by
    intro outside
    have h := corner_euler_zero_beyond b base 0 outside
    rw [(jonesCoefficient_eq_one_iff b).mp unit] at h
    simp [oneCoefficient] at h
  cases base <;> simp only [Bool.false_eq_true,ite_false,ite_true] at notOutside ⊢ <;> omega

private theorem flip_const_is_toggle (base : Bool) {m : Nat} {ys : List Bool}
    (edge : FlipFrom base (List.replicate m base) ys) :
    ∃ i : Fin m, ys = List.ofFn (toggle (fun _ => base) i) := by
  induction m generalizing ys with
  | zero => cases edge
  | succ m ih =>
    rw [List.replicate_succ] at edge
    cases edge with
    | here =>
      exact ⟨0,by simp [List.ofFn_succ,toggle,Fin.succ_ne_zero,ofFn_const_eq_replicate]⟩
    | there _ tail =>
      obtain ⟨i,rfl⟩ := ih tail
      exact ⟨i.succ,by simp [List.ofFn_succ,toggle,Ne.symm (Fin.succ_ne_zero i)] <;> rfl⟩

/-- The state graph loop test characterizes adequacy at a corner. -/
theorem adequate_of_no_corner_loop (b : Braid) (base : Bool) (noLoop : ∀ i, ¬ CornerLoop b base i) :
    IsAdequateAt b base := by
  intro ys edge
  obtain ⟨i,rfl⟩ := flip_const_is_toggle base edge
  have separate := fun path => noLoop i ((corner_diagonal_connected_iff b.word base i).mp path)
  have drops := (toggle_merges_iff b.word (fun _ => base) i).mpr separate
  rw [freeCircles_ofFn,freeCircles_const_code]
  have positive := componentCount_positive (rows b.word (toggle (fun _ => base) i))
  omega

/-- A nontrivial unit-Jones knot with raw corner degree zero must have
loops on both sides of that smoothing. -/
theorem opposite_loop_sides_of_unit_at_zero_endpoint (b : Braid) (base : Bool) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (endpoint : cornerQuantum b base = 0) :
    ∃ i j, CornerLoop b base i ∧ CornerLoop b base j ∧ crossingTag b base i ≠ crossingTag b base j := by
  have someLoop : ∃ i, CornerLoop b base i := by
    apply Classical.byContradiction
    intro noLoop
    exact nontrivial (detects_for_adequate_corner b knot base
      (adequate_of_no_corner_loop b base (fun i hi => noLoop ⟨i,hi⟩)) unit)
  obtain ⟨i, hi⟩ := someLoop
  refine ⟨i, ?_⟩
  apply Classical.byContradiction
  intro none
  have same : ∀ j, CornerLoop b base j → crossingTag b base j = crossingTag b base i := by
    intro j hj
    exact Classical.byContradiction (fun h => none ⟨j,hi,hj,Ne.symm h⟩)
  exact (corner_endpoint_ne_zero_of_unit_of_same_side_loops b base _ same ⟨i,hi⟩ unit) endpoint

end Jones.Khovanov.Adequacy
