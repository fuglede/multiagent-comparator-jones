import Proofs.SmoothingLoopSides
import Proofs.CornerConflictCovers

/-! Evaluate the signed sum of independent switches in an arbitrary smoothing. -/
namespace Jones.Khovanov.Adequacy

open scoped Classical

/-- Eligible loops on the specified side of the current smoothing. -/
noncomputable def eligibleLoopSide (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (eligible : List (Fin b.word.length)) : List (Fin b.word.length) :=
  (eligible.filter fun i => decide (LoopAt b bits i)).filter fun i => smoothingTag b bits i == side

@[simp] theorem mem_eligibleLoopSide {b : Braid} {bits : Fin b.word.length → Bool} {side : Bool}
    {eligible : List (Fin b.word.length)} {i : Fin b.word.length} :
    i ∈ eligibleLoopSide b bits side eligible ↔ i ∈ eligible ∧ LoopAt b bits i ∧ smoothingTag b bits i = side := by
  simp [eligibleLoopSide, and_comm]

/-- Each loop on the right conflicts with at least one selected loop on the left. -/
def SmoothingLoopCovers (b : Braid) (bits : Fin b.word.length → Bool)
    (picked right : List (Fin b.word.length)) : Prop :=
  ∀ j ∈ right, ∃ i ∈ picked, ¬ LoopAt b (switchedCodeFrom bits [i]) j

noncomputable def smoothingSignedCoverSum (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (eligible : List (Fin b.word.length)) : Int :=
  sumOverSubsets (fun chosen =>
    if SmoothingLoopCovers b bits chosen (eligibleLoopSide b bits (!side) eligible) then
      paritySign (chosen.length : Int) else 0) (eligibleLoopSide b bits side eligible)

noncomputable def smoothingIndependentWeight (b : Braid) (bits : Fin b.word.length → Bool)
    (picked : List (Fin b.word.length)) : Int :=
  if IndependentSwitchesFrom b bits picked then paritySign (picked.length : Int) else 0

private theorem smoothingIndependentWeight_perm (b : Braid) (bits : Fin b.word.length → Bool)
    {xs ys : List (Fin b.word.length)} (perm : xs.Perm ys) :
    smoothingIndependentWeight b bits xs = smoothingIndependentWeight b bits ys := by
  have same : IndependentSwitchesFrom b bits xs ↔ IndependentSwitchesFrom b bits ys := by
    simp only [IndependentSwitchesFrom, perm.mem_iff]
  unfold smoothingIndependentWeight
  rw [perm.length_eq]
  by_cases independent : IndependentSwitchesFrom b bits ys
  · rw [ite_eq_left independent, ite_eq_left (same.mpr independent)]
  · rw [ite_eq_right independent, ite_eq_right (fun h => independent (same.mp h))]

private theorem sum_independent_right (b : Braid) (bits : Fin b.word.length → Bool) (side : Bool)
    (left right : List (Fin b.word.length))
    (leftSide : ∀ i ∈ left, LoopAt b bits i ∧ smoothingTag b bits i = side)
    (rightSide : ∀ j ∈ right, LoopAt b bits j ∧ smoothingTag b bits j = !side) :
    sumOverSubsets (fun chosen => smoothingIndependentWeight b bits (left ++ chosen)) right =
      if SmoothingLoopCovers b bits left right then paritySign (left.length : Int) else 0 := by
  let allowed (j : Fin b.word.length) : Bool := decide (∀ i ∈ left, LoopAt b (switchedCodeFrom bits [i]) j)
  let sign := paritySign (left.length : Int)
  have filteredEmpty : right.filter allowed = [] ↔ SmoothingLoopCovers b bits left right := by
    rw [List.filter_eq_nil_iff]
    simp [allowed, SmoothingLoopCovers]
  calc
    _ = sumOverSubsets (fun chosen => sign * subsetGuard allowed (fun subset => paritySign (subset.length : Int)) chosen) right := by
      apply subsetSum_congr right
      intro chosen sub
      rw [smoothingIndependentWeight, independent_append_iff_cross_side_switches leftSide
        (fun j hj => rightSide j (sub hj))]
      have allAllowed : (∀ j ∈ chosen, allowed j = true) ↔ ∀ i ∈ left, ∀ j ∈ chosen, LoopAt b (switchedCodeFrom bits [i]) j := by
        simp only [allowed, decide_eq_true_eq]
        exact ⟨fun h i hi j hj => h j hj i hi, fun h j hj i hi => h i hi j hj⟩
      rw [subsetGuard, List.length_append, Int.natCast_add, paritySign_add]
      by_cases good : ∀ j ∈ chosen, allowed j = true
      · rw [ite_eq_left good, ite_eq_left (allAllowed.mp good)]
      · rw [ite_eq_right good, ite_eq_right (fun h => good (allAllowed.mpr h)), Int.mul_zero]
    _ = sign * sumOverSubsets (fun chosen => paritySign (chosen.length : Int)) (right.filter allowed) := by
      rw [subsetSum_mul, subsetSum_filter]
    _ = _ := by
      rw [subsetSum_parity]
      by_cases cover : SmoothingLoopCovers b bits left right
      · rw [ite_eq_left cover, ite_eq_left (filteredEmpty.mpr cover), Int.mul_one]
      · rw [ite_eq_right cover, ite_eq_right (fun h => cover (filteredEmpty.mp h)), Int.mul_zero]

/-- Summing over the other side cancels every left selection that leaves a
compatible loop on the right. This applies after a switch as well as at a corner. -/
theorem smoothing_independent_sum_eq_signed_covers (b : Braid) (bits : Fin b.word.length → Bool)
    (side : Bool) (eligible : List (Fin b.word.length)) :
    sumOverSubsets (smoothingIndependentWeight b bits) eligible = smoothingSignedCoverSum b bits side eligible := by
  let left := eligibleLoopSide b bits side eligible
  let right := eligibleLoopSide b bits (!side) eligible
  let isLoop (i : Fin b.word.length) : Bool := decide (LoopAt b bits i)
  have onlyLoops : sumOverSubsets (smoothingIndependentWeight b bits) eligible =
      sumOverSubsets (smoothingIndependentWeight b bits) (eligible.filter isLoop) := by
    rw [← subsetSum_filter]
    apply subsetSum_congr eligible
    intro picked _
    unfold subsetGuard
    by_cases independent : IndependentSwitchesFrom b bits picked
    · have all : ∀ i ∈ picked, isLoop i = true := fun i hi => decide_eq_true (independent.1 i hi)
      rw [ite_eq_left all]
    · simp [smoothingIndependentWeight, independent]
  have tags (i : Fin b.word.length) : (smoothingTag b bits i == !side) = !(smoothingTag b bits i == side) := by
    cases smoothingTag b bits i <;> cases side <;> rfl
  have perm : (left ++ right).Perm (eligible.filter isLoop) := by
    simpa only [left, right, eligibleLoopSide, tags, isLoop] using
      List.filter_append_perm (fun i => smoothingTag b bits i == side) (eligible.filter isLoop)
  rw [onlyLoops, ← subsetSum_perm perm _ (smoothingIndependentWeight_perm b bits), subsetSum_append,
    smoothingSignedCoverSum]
  apply subsetSum_congr left
  intro chosen sub
  apply sum_independent_right b bits side
  · intro i hi
    exact (mem_eligibleLoopSide.mp (sub hi)).2
  · intro j hj
    exact (mem_eligibleLoopSide.mp hj).2

/-- An eligible loop compatible with every opposite-side loop makes the
signed independent-switch sum vanish. -/
theorem smoothing_independent_sum_eq_zero_of_isolated (b : Braid) (bits : Fin b.word.length → Bool)
    (eligible : List (Fin b.word.length)) {i : Fin b.word.length} (mem : i ∈ eligible)
    (loop : LoopAt b bits i)
    (compatible : ∀ j ∈ eligible, LoopAt b bits j → smoothingTag b bits j ≠ smoothingTag b bits i →
      LoopAt b (switchedCodeFrom bits [j]) i) :
    sumOverSubsets (smoothingIndependentWeight b bits) eligible = 0 := by
  let side := !(smoothingTag b bits i)
  have onRight : i ∈ eligibleLoopSide b bits (!side) eligible := mem_eligibleLoopSide.mpr
    ⟨mem, loop, by simp [side]⟩
  rw [smoothing_independent_sum_eq_signed_covers b bits side, smoothingSignedCoverSum]
  calc
    _ = sumOverSubsets (fun _ => 0) (eligibleLoopSide b bits side eligible) := by
      apply subsetSum_congr (eligibleLoopSide b bits side eligible)
      intro picked sub
      apply ite_eq_right
      intro cover
      obtain ⟨j, hj, conflict⟩ := cover i onRight
      obtain ⟨belongs, loopJ, tagJ⟩ := mem_eligibleLoopSide.mp (sub hj)
      have other : smoothingTag b bits j ≠ smoothingTag b bits i := by
        rw [tagJ]
        dsimp [side]
        cases smoothingTag b bits i <;> decide
      exact conflict (compatible j belongs loopJ other)
    _ = 0 := subsetSum_zero _

end Jones.Khovanov.Adequacy
