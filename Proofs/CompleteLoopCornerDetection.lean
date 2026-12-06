import Proofs.CompleteLoopCornerSecond
import Proofs.ClosurePermutation
import Proofs.MinimalBraid
import Proofs.SingletonSplitEuler
import Proofs.TwoStrandDetection

/-! Evaluate the inward coefficient from the two largest selections on the nonsingleton side. -/
namespace Jones.Khovanov.Adequacy

open ConcreteCube

private theorem sum_full_selection_weight (xs : List α) (full : Int) :
    sumOverSubsets (fun picked => if picked.length = xs.length then full else 0) xs = full := by
  induction xs generalizing full with
  | nil => simp [sumOverSubsets]
  | cons x xs ih =>
    simp only [sumOverSubsets, List.length_cons]
    have skip : sumOverSubsets (fun picked => if picked.length = xs.length + 1 then full else 0) xs = 0 := by
      calc
        _ = sumOverSubsets (fun picked => if picked.length = xs.length then 0 else 0) xs := by
          apply subsetSum_congr_sublist
          intro picked sub
          have size := sub.length_le
          have tooLong : picked.length ≠ xs.length + 1 := by omega
          simp [tooLong]
        _ = 0 := ih 0
    simpa [skip] using ih full

private def inwardSelectionWeight (b : Braid) (base : Bool) (offset : Int)
    (picked : List (Fin b.word.length)) : Int :=
  paritySign (picked.length : Int) *
    labelCoefficient (componentCount (rows b.word (switchedCode base picked)) - 1)
      (if base then (picked.length : Int) - offset else offset - picked.length)

private theorem sum_inward_eq_selection_sum (b : Braid) (base : Bool) (offset : Int)
    (oneCircle : componentCount (cornerRows b.word base) = 1)
    (eligible : List (Fin b.word.length)) (nd : eligible.Nodup) :
    sumOverSubsets (fun chosen => cubeEulerTerm b.word (cornerQuantum b base + (if base then -offset else offset))
      (switchedCode base chosen)) eligible =
      cornerSign b base * sumOverSubsets (inwardSelectionWeight b base offset) eligible := by
  have term (bits : Fin b.word.length → Bool) :
      cubeEulerTerm b.word (cornerQuantum b base + (if base then -offset else offset)) bits =
        cornerSign b base * inwardSelectionWeight b base offset (selectedCrossings base bits) := by
    have label : cornerQuantum b base + (if base then -offset else offset) -
        quantumShift b.word (codeHeight bits) =
          (if base then ((selectedCrossings base bits).length : Int) - offset
            else offset - (selectedCrossings base bits).length) := by
      rw [selectedCrossings_length]
      have height := codeHeight_le bits
      cases base <;> simp only [cornerRows] at oneCircle <;>
        simp only [cornerQuantum, Bool.false_eq_true, ite_false, ite_true, lowerDegree, upperDegree,
          freeCircles_const_code, oneCircle, Nat.sub_self, Int.natCast_zero, quantumShift, homologicalDegree] <;> omega
    rw [cubeEulerTerm, corner_term_sign, label, inwardSelectionWeight, switchedCode_selectedCrossings, Int.mul_assoc]
  have stable {left right : List (Fin b.word.length)} (same : left.Perm right) :
      inwardSelectionWeight b base offset left = inwardSelectionWeight b base offset right := by
    unfold inwardSelectionWeight
    rw [same.length_eq, switched_of_perm base same]
  rw [← subsetSum_mul]
  apply subsetSum_congr_sublist eligible
  intro chosen sub
  rw [term, stable (selectedCrossings_switched_perm base chosen (sub.nodup nd))]

private theorem label_at_inward_end (base : Bool) (m : Nat) :
    labelCoefficient m (if base then -(m : Int) else (m : Int)) = 1 := by
  cases base
  · exact (labelCoefficient_endpoints m).2
  · exact (labelCoefficient_endpoints m).1

private theorem label_one_step_from_inward_end (base : Bool) (m : Nat) :
    labelCoefficient m (if base then -(m : Int) + 2 else (m : Int) - 2) = m := by
  cases base
  · exact (labelCoefficient_second_endpoints m).2
  · exact (labelCoefficient_second_endpoints m).1

private theorem label_beyond_inward_end (base : Bool) (m : Nat) (d : Int) (outside : (m : Int) < d) :
    labelCoefficient m (if base then -d else d) = 0 := by
  apply labelCoefficient_outside
  cases base
  · exact .inr outside
  · exact .inl (by simp only [ite_true]; omega)

set_option maxHeartbeats 1000000 in
theorem inward_sum_of_complete_selection_with_singleton (b : Braid) (base side : Bool)
    (i : Fin b.word.length) (right : List (Fin b.word.length)) (nd : (i :: right).Nodup)
    (singleton : CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (oneCircle : componentCount (cornerRows b.word base) = 1) (large : 3 ≤ right.length)
    (complete : ∀ j ∈ right, CornerLoopConflict b base i j) :
    let offset : Int := 2 * ((right.length : Int) - 1)
    sumOverSubsets (fun chosen => cubeEulerTerm b.word (cornerQuantum b base + (if base then -offset else offset))
      (switchedCode base chosen)) (i :: right) = cornerSign b base * paritySign (right.length : Int) := by
  let offset : Int := 2 * ((right.length : Int) - 1)
  let weight := inwardSelectionWeight b base offset
  dsimp only
  rw [sum_inward_eq_selection_sum b base offset oneCircle (i :: right) nd]
  change cornerSign b base * (sumOverSubsets weight right + sumOverSubsets (fun picked => weight (i :: picked)) right)
    = cornerSign b base * paritySign (right.length : Int)
  rw [← subsetSum_add]
  congr 1
  have sums : sumOverSubsets (fun picked => weight picked + weight (i :: picked)) right =
      sumOverSubsets (fun picked => if picked.length = right.length then paritySign (right.length : Int) else 0) right := by
    apply subsetSum_congr_sublist
    intro picked sub
    have size := sub.length_le
    have pickedSide (j) (hj : j ∈ picked) := rightSide j (sub.subset hj)
    have pickedND := (sub.cons_cons i).nodup nd
    have freeWithout : componentCount (rows b.word (switchedCode base picked)) - 1 = picked.length := by
      rw [corner_same_side_loops_split b base picked (List.nodup_cons.mp pickedND).2 (!side)
        (fun j hj => (pickedSide j hj).2) (fun j hj => (pickedSide j hj).1), oneCircle]
      omega
    have singletonSide : ∀ j ∈ [i], CornerLoop b base j ∧ crossingTag b base j = side := by
      intro j hj
      exact (List.mem_singleton.mp hj).symm ▸ singleton
    have freeWith : componentCount (rows b.word (switchedCode base (i :: picked))) - 1 =
        if picked = [] then 1 else picked.length - 1 := by
      by_cases empty : picked = []
      · subst picked
        rw [corner_same_side_loops_split b base [i] pickedND side
          (fun j hj => (singletonSide j hj).2) (fun j hj => (singletonSide j hj).1), oneCircle]
        rfl
      · have count := circleCount_add_two_of_complete_selection b base side [i] picked pickedND
          singletonSide pickedSide (by simp) empty
          (fun j hj k hk => (List.mem_singleton.mp hj).symm ▸ complete k (sub.subset hk))
        simp only [List.singleton_append, List.length_cons, oneCircle] at count
        simp only [empty, ite_false]
        omega
    simp only [weight, inwardSelectionWeight, freeWithout, freeWith, List.length_cons, Int.natCast_add,
      Int.natCast_one, paritySign_add_one]
    by_cases full : picked.length = right.length
    · have nonempty : picked ≠ [] := by intro nil; simp [nil] at full; omega
      have lena : (if base then (picked.length : Int) - offset else offset - picked.length) =
          (if base then -(picked.length : Int) + 2 else (picked.length : Int) - 2) := by
        cases base <;> simp <;> omega
      have lenb : (if base then (picked.length : Int) + 1 - offset else offset - (picked.length + 1)) =
          (if base then -((picked.length - 1 : Nat) : Int) + 2 else ((picked.length - 1 : Nat) : Int) - 2) := by
        cases base <;> simp <;> omega
      rw [lena, lenb, ite_eq_right nonempty, label_one_step_from_inward_end, label_one_step_from_inward_end]
      simp only [full, ite_true, Int.neg_mul, ← Int.sub_eq_add_neg, ← Int.mul_sub]
      rw [show (right.length : Int) - ((right.length - 1 : Nat) : Int) = 1 by omega, Int.mul_one]
    · by_cases almost : picked.length + 1 = right.length
      · have nonempty : picked ≠ [] := by intro nil; simp [nil] at almost; omega
        have lena : (if base then (picked.length : Int) - offset else offset - picked.length) =
            (if base then -(picked.length : Int) else (picked.length : Int)) := by
          cases base <;> simp <;> omega
        have lenb : (if base then (picked.length : Int) + 1 - offset else offset - (picked.length + 1)) =
            (if base then -((picked.length - 1 : Nat) : Int) else ((picked.length - 1 : Nat) : Int)) := by
          cases base <;> simp <;> omega
        rw [lena, lenb, ite_eq_right nonempty, label_at_inward_end, label_at_inward_end]
        simp [full]
        omega
      · have lena : (if base then (picked.length : Int) - offset else offset - picked.length) =
            (if base then -(offset - picked.length) else offset - picked.length) := by
          cases base <;> simp <;> omega
        have lenb : (if base then (picked.length : Int) + 1 - offset else offset - (picked.length + 1)) =
            (if base then -(offset - (picked.length + 1)) else offset - (picked.length + 1)) := by
          cases base <;> simp <;> omega
        have boundA : (picked.length : Int) < offset - picked.length := by omega
        have boundB : ((if picked = [] then 1 else picked.length - 1 : Nat) : Int) < offset - (picked.length + 1) := by
          by_cases empty : picked = []
          · simp only [empty, ite_true, List.length_nil]
            omega
          · simp only [empty, ite_false]
            omega
        rw [lena, lenb, label_beyond_inward_end _ _ _ boundA, label_beyond_inward_end _ _ _ boundB]
        simp [full]
  rw [sums, sum_full_selection_weight]

theorem inward_coefficient_of_complete_all_loops_with_singleton (b : Braid) (knot : IsKnot b)
    (base side : Bool) (i : Fin b.word.length)
    (allLoops : ∀ j : Fin b.word.length, CornerLoop b base j)
    (single : cornerLoopSide b base side = [i])
    (large : 3 ≤ (cornerLoopSide b base (!side)).length)
    (complete : ∀ j ∈ cornerLoopSide b base (!side), CornerLoopConflict b base i j) :
    let offset : Int := 2 * ((b.word.length : Int) - 2)
    reducedChainEulerCoefficient b (cornerQuantum b base + (if base then -offset else offset)) =
      cornerSign b base * paritySign ((cornerLoopSide b base (!side)).length : Int) := by
  let right := cornerLoopSide b base (!side)
  have perm : (i :: right).Perm (List.finRange b.word.length) := by
    simpa only [single, List.singleton_append] using all_loops_side_partition b base side allLoops
  have length : b.word.length = right.length + 1 := by simpa using perm.length_eq.symm
  have offset : 2 * ((b.word.length : Int) - 2) = 2 * ((right.length : Int) - 1) := by omega
  have stable {xs ys : List (Fin b.word.length)} (same : xs.Perm ys) (q : Int) :
      cubeEulerTerm b.word q (switchedCode base xs) = cubeEulerTerm b.word q (switchedCode base ys) := by
    rw [switched_of_perm base same]
  dsimp only
  rw [offset, euler_eq_corner_subset_sum, ← subsetSum_perm perm _ (fun h => stable h _)]
  exact inward_sum_of_complete_selection_with_singleton b base side i right
    (perm.nodup_iff.mpr (List.nodup_finRange _)) (mem_cornerLoopSide.mp (single ▸ List.mem_singleton_self i))
    (fun _ h => mem_cornerLoopSide.mp h) (corner_circleCount_eq_one_of_all_loops b knot base allLoops) large complete

/-- A unit-Jones knot with a complete all-loop corner and both sides occupied has three crossings. -/
theorem length_eq_three_of_complete_all_loops_of_unit (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ [])
    (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) :
    b.word.length = 3 := by
  have normalized := (jonesCoefficient_eq_one_iff b).mp unit
  have cornerZero : cornerQuantum b base = 0 := by
    have endpoint := corner_endpoint_coeff_of_complete_conflict b base side leftNonempty rightNonempty complete
    rw [normalized] at endpoint
    apply Classical.byContradiction
    intro nonzero
    simp only [oneCoefficient, nonzero, ite_false, cornerSign, paritySign] at endpoint
    split at endpoint <;> omega
  have short (tag : Bool) (singleLength : (cornerLoopSide b base tag).length = 1)
      (otherNonempty : cornerLoopSide b base (!tag) ≠ [])
      (otherLength : (cornerLoopSide b base (!tag)).length ≠ 1)
      (edges : ∀ i ∈ cornerLoopSide b base tag, ∀ j ∈ cornerLoopSide b base (!tag),
        CornerLoopConflict b base i j) : b.word.length = 3 := by
    obtain ⟨i, single⟩ := List.length_eq_one_iff.mp singleLength
    have partition := (all_loops_side_partition b base tag allLoops).length_eq
    rw [List.length_append, List.length_finRange, singleLength] at partition
    have positive := List.length_pos_iff.mpr otherNonempty
    apply Classical.byContradiction
    intro tooLong
    have large : 3 ≤ (cornerLoopSide b base (!tag)).length := by omega
    have inward := inward_coefficient_of_complete_all_loops_with_singleton b knot base tag i
      allLoops single large (edges i (single ▸ List.mem_singleton_self i))
    dsimp only at inward
    have nonzero : cornerQuantum b base +
        (if base then -(2 * ((b.word.length : Int) - 2)) else 2 * ((b.word.length : Int) - 2)) ≠ 0 := by
      cases base <;> simp [cornerZero] <;> omega
    rw [normalized, oneCoefficient, ite_eq_right nonzero] at inward
    unfold cornerSign paritySign at inward
    split at inward <;> split at inward <;> omega
  rcases one_singleton_side_of_complete_all_loops_of_unit b knot base side unit cornerZero
    allLoops leftNonempty rightNonempty complete with ⟨single, other⟩ | ⟨other, single⟩
  · exact short side single rightNonempty other complete
  · apply short (!side) single (by simpa using leftNonempty) (by simpa using other)
    intro i hi j hj
    exact (cornerLoopConflict_symm b base j i).mp (complete j (by simpa using hj) i hi)

/-- A unit-Jones knot with two nonempty, completely conflicting sides
at an all-loop corner is the unknot. -/
theorem detects_of_complete_all_loops (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ [])
    (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side),
      CornerLoopConflict b base i j) : IsUnknot b := by
  have length := length_eq_three_of_complete_all_loops_of_unit b knot base side unit
    allLoops leftNonempty rightNonempty complete
  have coverage := MinimalBraid.usesEveryGenerator_of_knot b.word knot
  have subset : List.finRange b.gaps ⊆ b.word.map Crossing.index := fun i _ => coverage i
  have width : b.gaps ≤ b.word.length := by simpa using (List.nodup_finRange b.gaps).length_le_of_subset subset
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  by_cases narrow : b.gaps ≤ 1
  · exact TwoStrand.detectsUnknot_of_gaps_le_one b narrow unit
  · exact MinimalBraid.isUnknot_of_knot_length b.word knot (by omega)

end Jones.Khovanov.Adequacy
