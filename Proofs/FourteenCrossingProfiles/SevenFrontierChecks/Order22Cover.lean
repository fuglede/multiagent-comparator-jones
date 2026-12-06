import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22InputCheck
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Slice0
import Proofs.FourteenCrossingProfiles.SevenFrontierChecks.Order22Slice15

namespace Jones.FourteenCrossing.SevenFrontier.Order22

open AdjacentProjection ThirteenCrossing

private def sizes : List Nat := [15, 15]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem reduces {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  apply reduces_of_sevenPackedSlices (sizes := sizes) checkedReplays declared_eq _ _ eligible knot unit
  · decide +kernel
  · simp only [sizes, consecutiveSlices, List.all_cons, List.all_nil, Bool.and_eq_true, Nat.reduceAdd]
    exact ⟨slice0, slice15, True.intro⟩

/-- The signing cover leaves a single explicit candidate for this order. -/
theorem reduces_to_single_signing {w : BraidWord 6}
    (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w = pendingSigning := by
  simpa only [pending, List.mem_singleton] using reduces eligible knot unit

private abbrev indices : List (Fin 6) := pendingSigning.map Crossing.index

open ClosurePermutation in
private theorem connectedToZero (x : Fin 7) : SameCycle indices 0 x.val := by
  have atFive : SameCycle indices 0 5 := SameCycle.follow_step indices (x := 0) (by decide)
  have atThree : SameCycle indices 0 3 := atFive.trans (SameCycle.follow_step indices (x := 5) (by decide))
  have atOne : SameCycle indices 0 1 := atThree.trans (SameCycle.follow_step indices (x := 3) (by decide))
  have atSix : SameCycle indices 0 6 := atOne.trans (SameCycle.follow_step indices (x := 1) (by decide))
  have atFour : SameCycle indices 0 4 := atSix.trans (SameCycle.follow_step indices (x := 6) (by decide))
  have atTwo : SameCycle indices 0 2 := atFour.trans (SameCycle.follow_step indices (x := 4) (by decide))
  have bound := x.isLt
  have oneOf : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 := by omega
  rcases oneOf with h | h | h | h | h | h | h <;> rw [h]
  · exact .refl _
  · exact atOne
  · exact atTwo
  · exact atThree
  · exact atFour
  · exact atFive
  · exact atSix

theorem pendingKnot : IsKnot ⟨6, pendingSigning⟩ := by
  refine (ClosurePermutation.isKnot_iff_singleCycle _).mpr fun x y => ?_
  exact (connectedToZero x).symm.trans (connectedToZero y)

end Jones.FourteenCrossing.SevenFrontier.Order22
