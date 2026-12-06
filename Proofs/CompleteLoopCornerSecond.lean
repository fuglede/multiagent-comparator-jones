import Proofs.CompleteLoopCorner
import Proofs.CornerSecondNonloopCovers

/-! Evaluate the second raw coefficient of a complete bipartite all-loop corner. -/
namespace Jones.Khovanov.Adequacy

open scoped Classical

private theorem sum_only_empty (xs : List α) (value : Int) :
    sumOverSubsets (fun picked => if picked = [] then value else 0) xs = value := by
  induction xs with
  | nil => simp [sumOverSubsets]
  | cons x xs ih => simp only [sumOverSubsets, List.cons_ne_nil, ite_false, subsetSum_zero, ih, Int.add_zero]

private theorem sum_signed_size_moment (a : Int) (xs : List α) :
    sumOverSubsets (fun picked => paritySign (picked.length : Int) * (a + (picked.length : Int))) xs =
      match xs with
      | [] => a
      | [_] => -1
      | _ :: _ :: _ => 0 := by
  induction xs generalizing a with
  | nil => simp [sumOverSubsets, paritySign]
  | cons x xs ih =>
    rw [sumOverSubsets]
    have step : (fun picked => paritySign ((x :: picked).length : Int) * (a + ((x :: picked).length : Int))) =
        fun picked => (-1) * (paritySign (picked.length : Int) * ((a + 1) + (picked.length : Int))) := by
      funext picked
      have len : ((x :: picked).length : Int) = (picked.length : Int) + 1 := by simp
      rw [len, paritySign_add_one, Int.neg_one_mul, Int.neg_mul]
      congr 2
      omega
    rw [step, subsetSum_mul, ih a, ih (a + 1)]
    cases xs with
    | nil => simp; omega
    | cons y ys => cases ys <;> simp

private def signedSize (xs : List α) : Int := paritySign (xs.length : Int) * (xs.length : Int)

private theorem sum_signed_size (xs : List α) :
    sumOverSubsets signedSize xs = if xs.length = 1 then -1 else 0 := by
  have moment := sum_signed_size_moment 0 xs
  simp only [Int.zero_add] at moment
  change sumOverSubsets signedSize xs = _ at moment
  cases xs with
  | nil => simpa using moment
  | cons head tail => cases tail <;> simpa using moment

private def completeSelectionWeight (left right : List α) : Int :=
  paritySign ((left ++ right).length : Int) *
    (if left ≠ [] ∧ right ≠ [] then 1 else ((left ++ right).length : Int))

private theorem sum_complete_right (left right : List α) (nonempty : right ≠ []) :
    sumOverSubsets (completeSelectionWeight left) right =
      (if left = [] then (if right.length = 1 then -1 else 0) else 0) +
        signedSize left - (if left = [] then 0 else paritySign (left.length : Int)) := by
  by_cases leftEmpty : left = []
  · subst left
    have weights : completeSelectionWeight ([] : List α) = signedSize := by
      funext picked
      simp [completeSelectionWeight, signedSize]
    rw [weights]
    simpa [signedSize] using sum_signed_size right
  have split : sumOverSubsets (completeSelectionWeight left) right =
      sumOverSubsets (fun picked => (if picked = [] then signedSize left else 0) +
        paritySign (left.length : Int) * (if picked = [] then 0 else paritySign (picked.length : Int))) right := by
    apply subsetSum_congr
    intro picked _
    by_cases empty : picked = []
    · subst picked
      simp [completeSelectionWeight, signedSize]
    · simp [completeSelectionWeight, leftEmpty, empty, paritySign_add]
  rw [split, subsetSum_add, sum_only_empty, subsetSum_mul, subsetSum_nonempty_parity nonempty]
  simp [leftEmpty, Int.sub_eq_add_neg]

private theorem sum_complete_choices (left right : List α) (leftNonempty : left ≠ []) (rightNonempty : right ≠ []) :
    sumOverSubsets (fun pickedLeft => sumOverSubsets (completeSelectionWeight pickedLeft) right) left =
      1 - (if left.length = 1 then 1 else 0) - (if right.length = 1 then 1 else 0) := by
  have split : sumOverSubsets (fun pickedLeft => sumOverSubsets (completeSelectionWeight pickedLeft) right) left =
      sumOverSubsets (fun pickedLeft =>
        ((if pickedLeft = [] then (if right.length = 1 then -1 else 0) else 0) + signedSize pickedLeft) +
          (-1) * (if pickedLeft = [] then 0 else paritySign (pickedLeft.length : Int))) left := by
    apply subsetSum_congr
    intro pickedLeft _
    rw [sum_complete_right pickedLeft right rightNonempty, Int.neg_one_mul, Int.sub_eq_add_neg]
  rw [split, subsetSum_add, subsetSum_add, sum_only_empty, sum_signed_size, subsetSum_mul,
    subsetSum_nonempty_parity leftNonempty]
  split <;> split <;> decide

theorem sum_cornerSecondWeight_of_complete_selection (b : Braid) (base side : Bool)
    (left right : List (Fin b.word.length)) (nd : (left ++ right).Nodup)
    (leftSide : ∀ i ∈ left, CornerLoop b base i ∧ crossingTag b base i = side)
    (rightSide : ∀ j ∈ right, CornerLoop b base j ∧ crossingTag b base j = !side)
    (leftNonempty : left ≠ []) (rightNonempty : right ≠ [])
    (complete : ∀ i ∈ left, ∀ j ∈ right, CornerLoopConflict b base i j)
    (oneCircle : componentCount (cornerRows b.word base) = 1) :
    sumOverSubsets (cornerSecondWeight b base) (left ++ right) =
      1 - (if left.length = 1 then 1 else 0) - (if right.length = 1 then 1 else 0) := by
  rw [subsetSum_append, ← sum_complete_choices left right leftNonempty rightNonempty]
  apply subsetSum_congr_sublist left
  intro pickedLeft lsub
  apply subsetSum_congr_sublist right
  intro pickedRight rsub
  exact corner_second_weight_of_complete_selection b base side pickedLeft pickedRight
    ((lsub.append rsub).nodup nd)
    (fun i hi => leftSide i (lsub.subset hi))
    (fun j hj => rightSide j (rsub.subset hj))
    (fun i hi j hj => complete i (lsub.subset hi) j (rsub.subset hj)) oneCircle

/-- At a complete all-loop corner of a knot, the second coefficient
depends only on which sides are singletons and on the corner sign. -/
theorem corner_second_coefficient_of_complete_all_loops (b : Braid) (knot : IsKnot b) (base side : Bool)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ []) (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side), CornerLoopConflict b base i j) :
    reducedChainEulerCoefficient b (secondQuantum b base) = cornerSign b base *
      (1 - (if (cornerLoopSide b base side).length = 1 then 1 else 0) -
        (if (cornerLoopSide b base (!side)).length = 1 then 1 else 0)) := by
  have oneCircle := corner_circleCount_eq_one_of_all_loops b knot base allLoops
  let left := cornerLoopSide b base side
  let right := cornerLoopSide b base (!side)
  let all := List.finRange b.word.length
  have part : (left ++ right).Perm all := all_loops_side_partition b base side allLoops
  have distinct := part.nodup_iff.mpr (List.nodup_finRange _)
  have allKeep : all.filter (fun i => decide (CornerLoop b base i)) = all :=
    List.filter_eq_self.mpr fun i _ => decide_eq_true (allLoops i)
  have noneRemoved : all.filter (fun i => !decide (CornerLoop b base i)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i _
    simp [allLoops i]
  have second := corner_second_coefficient_eq_nonloop_covers b base (fun _ => side)
  change _ = _ * (sumOverSubsets (cornerSecondWeight b base) (all.filter (fun i => decide (CornerLoop b base i))) +
    cornerNonloopCoverSum b base (fun _ => side) (all.filter (fun i => decide (CornerLoop b base i)))
      (all.filter (fun i => !decide (CornerLoop b base i)))) at second
  rw [allKeep, noneRemoved, cornerNonloopCoverSum, Int.add_zero, ← subsetSum_perm part _ (cornerSecondWeight_perm b base),
    sum_cornerSecondWeight_of_complete_selection b base side left right distinct
      (fun _ h => mem_cornerLoopSide.mp h) (fun _ h => mem_cornerLoopSide.mp h)
      leftNonempty rightNonempty complete oneCircle] at second
  exact second

/-- A unit-Jones knot at such a raw endpoint has exactly one singleton side. -/
theorem one_singleton_side_of_complete_all_loops_of_unit (b : Braid) (knot : IsKnot b) (base side : Bool)
    (unit : jonesCoefficient b = oneCoefficient) (degree : cornerQuantum b base = 0)
    (allLoops : ∀ i : Fin b.word.length, CornerLoop b base i)
    (leftNonempty : cornerLoopSide b base side ≠ []) (rightNonempty : cornerLoopSide b base (!side) ≠ [])
    (complete : ∀ i ∈ cornerLoopSide b base side, ∀ j ∈ cornerLoopSide b base (!side), CornerLoopConflict b base i j) :
    ((cornerLoopSide b base side).length = 1 ∧ (cornerLoopSide b base (!side)).length ≠ 1) ∨
    ((cornerLoopSide b base side).length ≠ 1 ∧ (cornerLoopSide b base (!side)).length = 1) := by
  have nonzero : secondQuantum b base ≠ 0 := by
    cases base <;> simp [cornerQuantum, secondQuantum] at degree ⊢ <;> omega
  have count := corner_second_coefficient_of_complete_all_loops b knot base side allLoops leftNonempty rightNonempty complete
  rw [(jonesCoefficient_eq_one_iff b).mp unit, oneCoefficient, ite_eq_right nonzero] at count
  unfold cornerSign paritySign at count
  by_cases left : (cornerLoopSide b base side).length = 1 <;>
    by_cases right : (cornerLoopSide b base (!side)).length = 1 <;> simp [left, right] at count ⊢
  all_goals split at count <;> omega

end Jones.Khovanov.Adequacy
