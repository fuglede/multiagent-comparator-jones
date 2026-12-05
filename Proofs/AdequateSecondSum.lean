import Proofs.AdequateSwitchDeficit

/-!
# Signed summation at the second adequate coefficient

At a corner with `v` circles, the constant state contributes `v - 1`
after factoring out its sign. Each nonempty selection from a single
parallel class contributes its parity sign if the circle count is
saturated. The signed sum for each class is minus one.
-/

namespace Jones.Khovanov.Adequacy

open ConcreteCube

private def chosenEntries (base : Bool) : List α → List Bool → List α
  | a :: as, bit :: bits => if bit = base then chosenEntries base as bits else a :: chosenEntries base as bits
  | _, _ => []

private def classContribution [DecidableEq α] (a : α) (selected : List α) : Int :=
  if selected.all (· == a) then paritySign (selected.length : Int) else 0

private def secondWeight [DecidableEq α] (corner : Int) (selected : List α) : Int :=
  match selected with
  | [] => corner
  | a :: tail => -classContribution a tail

private theorem choices_pair_sum (m : Nat) (base : Bool) (f : List Bool → Int) :
    ((choices (m+1)).map f).sum = ((choices m).map fun bits => f (base :: bits) + f ((!base) :: bits)).sum := by
  rw [choices, sum_map_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro bits _
  cases base <;> simp [Int.add_comm]

private theorem sum_sub (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x - g x).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem classContribution_cons [DecidableEq α] (a : α) (xs : List α) :
    classContribution a (a :: xs) = -classContribution a xs := by
  simp only [classContribution, List.all_cons, beq_self_eq_true, Bool.true_and,
    List.length_cons, Int.natCast_add]
  split
  · exact paritySign_add_one _
  · rfl

private theorem classContribution_cons_of_ne [DecidableEq α] {a b : α} (distinct : b ≠ a) (xs : List α) :
    classContribution a (b :: xs) = 0 := by
  simp only [classContribution, List.all_cons, beq_eq_false_iff_ne.mpr distinct, Bool.false_and,
    Bool.false_eq_true, ite_false]

private theorem chosenEntries_pair [DecidableEq α] (base : Bool) (a : α) (xs : List α) (bits : List Bool) :
    chosenEntries base (a :: xs) (base :: bits) = chosenEntries base xs bits ∧
      chosenEntries base (a :: xs) ((!base) :: bits) = a :: chosenEntries base xs bits := by
  cases base <;> constructor <;> rfl

/-- Restricting the flag sum to one class, including the empty choice,
gives zero if that class occurs. -/
private theorem sum_classContribution [DecidableEq α] (base : Bool) (a : α) (entries : List α) :
    ((choices entries.length).map fun bits => classContribution a (chosenEntries base entries bits)).sum =
      if a ∈ entries then 0 else 1 := by
  induction entries with
  | nil => simp [choices, chosenEntries, classContribution, paritySign]
  | cons b entries ih =>
    rw [List.length_cons, choices_pair_sum _ base]
    by_cases same : b = a
    · subst b
      have allZero : ((choices entries.length).map fun tail =>
          classContribution a (chosenEntries base (a :: entries) (base :: tail)) +
            classContribution a (chosenEntries base (a :: entries) ((!base) :: tail))) =
          (choices entries.length).map (fun _ => (0 : Int)) := by
        apply List.map_congr_left
        intro tail _
        rw [(chosenEntries_pair base a entries tail).1, (chosenEntries_pair base a entries tail).2,
          classContribution_cons]
        omega
      rw [allZero, List.map_const', List.sum_replicate_int, Int.mul_zero]
      simp
    · have unchanged : ((choices entries.length).map fun tail =>
          classContribution a (chosenEntries base (b :: entries) (base :: tail)) +
            classContribution a (chosenEntries base (b :: entries) ((!base) :: tail))) =
          (choices entries.length).map (fun tail => classContribution a (chosenEntries base entries tail)) := by
        apply List.map_congr_left
        intro tail _
        rw [(chosenEntries_pair base b entries tail).1, (chosenEntries_pair base b entries tail).2,
          classContribution_cons_of_ne same, Int.add_zero]
      rw [unchanged, ih]
      simp [Ne.symm same]

private theorem eraseDups_nodup [DecidableEq α] (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons a tail =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup _⟩
    simp
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem eraseDups_length_cons [DecidableEq α] (a : α) (xs : List α) :
    (a :: xs).eraseDups.length = if a ∈ xs then xs.eraseDups.length else xs.eraseDups.length + 1 := by
  by_cases present : a ∈ xs
  · have permutation : (a :: xs).eraseDups.Perm xs.eraseDups :=
      (List.perm_ext_iff_of_nodup (eraseDups_nodup _) (eraseDups_nodup _)).mpr fun x => by
        simp only [List.mem_eraseDups, List.mem_cons]
        exact ⟨fun h => h.elim (fun eq => eq ▸ present) id, .inr⟩
    simpa [present] using permutation.length_eq
  · have permutation : (a :: xs).eraseDups.Perm (a :: xs.eraseDups) :=
      (List.perm_ext_iff_of_nodup (eraseDups_nodup _) (List.nodup_cons.mpr
        ⟨fun h => present (List.mem_eraseDups.mp h), eraseDups_nodup _⟩)).mpr fun x => by
        simp
    simpa [present] using permutation.length_eq

private theorem sum_secondWeight [DecidableEq α] (base : Bool) (corner : Int) (entries : List α) :
    ((choices entries.length).map fun bits => secondWeight corner (chosenEntries base entries bits)).sum =
      corner - entries.eraseDups.length := by
  induction entries with
  | nil => simp [choices, chosenEntries, secondWeight]
  | cons a entries ih =>
    rw [List.length_cons, choices_pair_sum _ base]
    have paired : ((choices entries.length).map fun bits =>
        secondWeight corner (chosenEntries base (a :: entries) (base :: bits)) +
          secondWeight corner (chosenEntries base (a :: entries) ((!base) :: bits))) =
          (choices entries.length).map (fun bits => secondWeight corner (chosenEntries base entries bits) -
            classContribution a (chosenEntries base entries bits)) := by
      apply List.map_congr_left
      intro bits _
      rw [(chosenEntries_pair base a entries bits).1, (chosenEntries_pair base a entries bits).2]
      rfl
    rw [paired, sum_sub, ih, sum_classContribution, eraseDups_length_cons]
    by_cases present : a ∈ entries <;> simp [present] <;> omega

private def edgeAt (b : Braid) (base : Bool) (i : Fin b.word.length) : Edge :=
  orderEdge (cornerEdge b.word base i)

/-- The quantum degree two steps inward from the indicated corner. -/
def secondQuantum (b : Braid) (base : Bool) : Int :=
  if base then upperDegree b - 2 else lowerDegree b + 2

/-- The homological Euler sign of the constant smoothing. -/
def cornerSign (b : Braid) (base : Bool) : Int :=
  paritySign (homologicalDegree b.word (if base then b.word.length else 0))

/-- The circle count for selections wholly within one nonempty parallel class. -/
def ParallelCountSaturated (b : Braid) (base : Bool) : Prop :=
  ∀ bits : Fin b.word.length → Bool,
    (selectedCrossings base bits) ≠ [] →
    (∃ e : Edge, ∀ i ∈ selectedCrossings base bits, orderEdge (cornerEdge b.word base i) = e) →
    componentCount (rows b.word bits) + 2 =
      componentCount (cornerRows b.word base) + (selectedCrossings base bits).length

private theorem chosenEntries_map (base : Bool) (indices : List ι) (entry : ι → α) (bits : ι → Bool) :
    chosenEntries base (indices.map entry) (indices.map bits) =
      (indices.filter fun i => bits i != base).map entry := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    by_cases same : bits i = base
    · simp [chosenEntries, same, ih]
    · simp [chosenEntries, same, bne_iff_ne, ih]

private theorem corner_term_sign (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool) :
    paritySign (homologicalDegree b.word (codeHeight bits)) =
      cornerSign b base * paritySign ((selectedCrossings base bits).length : Int) := by
  unfold cornerSign
  rw [← paritySign_add]
  have height := codeHeight_le bits
  have parity : homologicalDegree b.word (codeHeight bits) % 2 =
      (homologicalDegree b.word (if base then b.word.length else 0) +
        (selectedCrossings base bits).length) % 2 := by
    rw [selectedCrossings_length]
    cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true, homologicalDegree] <;> omega
  simp only [paritySign, parity]

private theorem corner_label_term (b : Braid) (base : Bool) (bits : Fin b.word.length → Bool)
    (empty : selectedCrossings base bits = []) :
    labelCoefficient (componentCount (rows b.word bits) - 1) (secondQuantum b base - quantumShift b.word (codeHeight bits)) =
      (componentCount (cornerRows b.word base) - 1 : Nat) := by
  have const : bits = fun _ => base := by
    funext i
    apply Classical.byContradiction
    intro differs
    have mem := mem_selectedCrossings.mpr differs
    rw [empty] at mem
    exact List.not_mem_nil mem
  have counts : rows b.word bits = cornerRows b.word base := by rw [const]; rfl
  have length := selectedCrossings_length base bits
  rw [empty, List.length_nil] at length
  have upper := codeHeight_le bits
  have height : codeHeight bits = if base then b.word.length else 0 := by
    cases base <;> simp only [Bool.false_eq_true, ite_false, ite_true] at length ⊢ <;> omega
  rw [counts, height]
  let free := componentCount (cornerRows b.word base) - 1
  have degree : secondQuantum b base - quantumShift b.word (if base then b.word.length else 0) =
      if base then (free : Int) - 2 else -(free : Int) + 2 := by
    cases base <;> simp [secondQuantum, lowerDegree, upperDegree, freeCircles_const_code, free, cornerRows] <;> omega
  rw [degree]
  cases base
  · exact (labelCoefficient_second_endpoints free).1
  · exact (labelCoefficient_second_endpoints free).2

private theorem second_term_weight (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (saturation : ParallelCountSaturated b base) (bits : Fin b.word.length → Bool) :
    cubeEulerTerm b.word (secondQuantum b base) bits =
      cornerSign b base * secondWeight (componentCount (cornerRows b.word base) - 1 : Nat)
        ((selectedCrossings base bits).map (edgeAt b base)) := by
  unfold cubeEulerTerm
  rw [corner_term_sign]
  cases chosen : selectedCrossings base bits with
  | nil =>
    rw [corner_label_term b base bits chosen]
    simp [secondWeight, paritySign]
  | cons i tail =>
    have first : i ∈ selectedCrossings base bits := by rw [chosen]; exact List.mem_cons_self
    have all_iff : (tail.map (edgeAt b base)).all (· == edgeAt b base i) ↔
        ∀ j ∈ selectedCrossings base bits, edgeAt b base j = edgeAt b base i := by
      rw [chosen]
      constructor
      · intro all j mem
        rcases List.mem_cons.mp mem with rfl | inTail
        · rfl
        · exact beq_iff_eq.mp (List.all_eq_true.mp all _ (List.mem_map_of_mem inTail))
      · intro all
        apply List.all_eq_true.mpr
        intro e mem
        obtain ⟨j, inTail, rfl⟩ := List.mem_map.mp mem
        exact beq_iff_eq.mpr (all j (List.mem_cons_of_mem _ inTail))
    by_cases mono : ∀ j ∈ selectedCrossings base bits, edgeAt b base j = edgeAt b base i
    · have nonempty : selectedCrossings base bits ≠ [] := by simp [chosen]
      have count := saturation bits nonempty ⟨edgeAt b base i, mono⟩
      have label := labelCoefficient_second_eq_one_of_count b base bits count
      have all := all_iff.mpr mono
      rw [secondQuantum, label]
      simp [secondWeight, classContribution, all, List.length_cons, Int.natCast_add, paritySign_add_one]
    · have existsOther : ∃ j ∈ selectedCrossings base bits, edgeAt b base i ≠ edgeAt b base j := by
        apply Classical.byContradiction
        intro missing
        apply mono
        intro j hj
        exact Classical.byContradiction (fun h => missing ⟨j,hj,Ne.symm h⟩)
      obtain ⟨j,hj,different⟩ := existsOther
      have vanish := labelCoefficient_second_eq_zero_of_distinct_switches b base adequate bits
        (mem_selectedCrossings.mp first) (mem_selectedCrossings.mp hj) different
      have notAll : (tail.map (edgeAt b base)).all (· == edgeAt b base i) = false :=
        Bool.eq_false_iff.mpr (fun h => mono (all_iff.mp h))
      rw [secondQuantum, vanish]
      simp [secondWeight, classContribution, notAll]

private theorem count_map_mul (xs : List α) (c : Int) (f : α → Int) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

/-- Once the circle count for parallel selections is known, the full
second-coefficient formula follows by summing the Boolean choices. -/
theorem adequate_second_coefficient_of_parallel_count (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (saturation : ParallelCountSaturated b base) :
    reducedChainEulerCoefficient b (secondQuantum b base) = cornerSign b base *
      (((cornerGraphVertices b.word base).length : Int) - 1 - (reducedCornerEdges b.word base).length) := by
  let entries := (List.finRange b.word.length).map (edgeAt b base)
  let free := componentCount (cornerRows b.word base) - 1
  have size : entries.length = b.word.length := by simp [entries]
  rw [reducedEuler_sum_codes]
  have terms (c : {bits // bits ∈ choices b.word.length}) :
      cubeEulerTerm b.word (secondQuantum b base) (codeOfChoice c) =
        cornerSign b base * secondWeight free (chosenEntries base entries c.val) := by
    rw [second_term_weight b base adequate saturation]
    have mapCode : (List.finRange b.word.length).map (codeOfChoice c) = c.val := by
      rw [← ofFn_codeOfChoice c]
      simp only [List.finRange, List.map_ofFn, Function.comp_def]
    have same := chosenEntries_map base (List.finRange b.word.length) (edgeAt b base) (codeOfChoice c)
    rw [mapCode] at same
    rw [same]
    rfl
  have listed : (choices b.word.length).attach.map
      (fun c => cornerSign b base * secondWeight free (chosenEntries base entries c.val)) =
        (choices b.word.length).map (fun flags => cornerSign b base * secondWeight free (chosenEntries base entries flags)) :=
    List.attach_map_val (f := fun flags => cornerSign b base * secondWeight free (chosenEntries base entries flags))
  rw [List.map_congr_left (fun c _ => terms c), listed, count_map_mul]
  have summed := sum_secondWeight base (free : Int) entries
  rw [size] at summed
  rw [summed]
  have positive : 0 < componentCount (cornerRows b.word base) := by
    obtain ⟨_, member, _, _⟩ := ResolutionComponents.marked_vertex_unique_block (cornerRows b.word base)
    rw [← ResolutionComponents.closedComponents_length]
    exact List.length_pos_of_mem member
  congr 1
  rw [cornerGraphVertices_length]
  change (free : Int) - entries.eraseDups.length = _ - 1 - entries.eraseDups.length
  dsimp only [free]
  omega

/-- No reduced edge represents more than two crossings at the corner. -/
def ParallelClassesAtMostTwo (b : Braid) (base : Bool) : Prop :=
  ∀ e : Edge, ((List.finRange b.word.length).filter fun i => orderEdge (cornerEdge b.word base i) == e).length ≤ 2

theorem parallel_count_saturated_of_at_most_two (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (atMostTwo : ParallelClassesAtMostTwo b base) : ParallelCountSaturated b base := by
  intro bits nonempty ⟨e, uniform⟩
  have nodup : (selectedCrossings base bits).Nodup := (List.nodup_finRange _).filter _
  have subset : selectedCrossings base bits ⊆
      (List.finRange b.word.length).filter (fun i => orderEdge (cornerEdge b.word base i) == e) := by
    intro i hi
    exact List.mem_filter.mpr ⟨by simp, beq_iff_eq.mpr (uniform i hi)⟩
  have size := Nat.le_trans (nodup.length_le_of_subset subset) (atMostTwo e)
  rw [show rows b.word bits = rows b.word (switchedCode base (selectedCrossings base bits)) by
    rw [switchedCode_selectedCrossings]]
  cases selection : selectedCrossings base bits with
  | nil => exact (nonempty selection).elim
  | cons i tail =>
    rw [selection] at uniform nodup size
    cases tail with
    | nil =>
      have count := single_corner_switch_count b base adequate i
      simp only [List.length_cons, List.length_nil]
      omega
    | cons j rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using size)
      subst rest
      have different : i ≠ j := by simpa using (List.nodup_cons.mp nodup).1
      have parallel := (uniform i List.mem_cons_self).trans
        (uniform j (List.mem_cons_of_mem _ List.mem_cons_self)).symm
      have count := two_parallel_corner_switches_count b base adequate different parallel
      simp only [List.length_cons, List.length_nil]
      omega

/-- In the multiplicity-two range the concrete second-coefficient
formula holds under just the one-sided adequacy hypothesis. -/
theorem adequate_second_coefficient_of_at_most_two (b : Braid) (base : Bool) (adequate : IsAdequateAt b base)
    (atMostTwo : ParallelClassesAtMostTwo b base) :
    reducedChainEulerCoefficient b (if base then upperDegree b - 2 else lowerDegree b + 2) =
      paritySign (homologicalDegree b.word (if base then b.word.length else 0)) *
        (((cornerGraphVertices b.word base).length : Int) - 1 - (reducedCornerEdges b.word base).length) :=
  adequate_second_coefficient_of_parallel_count b base adequate
    (parallel_count_saturated_of_at_most_two b base adequate atMostTwo)

/-- A one-sided adequate unit-Jones knot is unknotted if each edge
class at that corner has at most two crossings. -/
theorem detects_for_adequate_corner_of_at_most_two (b : Braid) (knot : IsKnot b) (base : Bool)
    (adequate : IsAdequateAt b base) (atMostTwo : ParallelClassesAtMostTwo b base)
    (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b :=
  detects_for_adequate_corner_of_second_coefficient b knot base adequate unit
    (adequate_second_coefficient_of_at_most_two b base adequate atMostTwo)

end Jones.Khovanov.Adequacy
