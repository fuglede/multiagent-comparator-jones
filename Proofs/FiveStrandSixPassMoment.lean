import Proofs.FiveStrandSixPassReplays
import Proofs.JonesPairMoment

/-! A second-moment constraint on every signing of the six-pass five-strand order. -/

namespace Jones.FiveStrandSixPass

/-- The double-deletion table shared by every signing of the six-pass order. -/
def pairFlags : List (List Bool) := [
  [false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false],
  [false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false,true,true,false,false],
  [false,false,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false],
  [false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false,true,true,true,true],
  [false,false,false,true,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false],
  [false,false,false,true,true,true,true,true,true,false,false,false,true,true,false,true,true,false],
  [false,false,false,true,true,false,true,true,false,true,true,false,false,false,true,true,true],
  [false,false,false,true,false,false,true,false,false,true,false,false,true,false,false,false],
  [false,false,false,true,true,true,true,false,false,false,true,false,false,true,false],
  [false,false,false,true,true,true,true,true,true,false,false,false,true,true],
  [false,false,false,true,true,false,true,true,false,true,true,false,false],
  [false,false,false,true,false,false,true,false,false,true,false,false],
  [false,false,false,true,true,true,true,false,false,false,true],
  [false,false,false,true,true,true,true,true,true,false],
  [false,false,false,true,true,false,true,true,false],
  [false,false,false,true,false,false,true,false],
  [false,false,false,true,true,true,true],
  [false,false,false,true,true,true],
  [false,false,false,true,true],
  [false,false,false,true],
  [false,false,false],
  [false,false],
  [false],
  []
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem pairFlags_eq : pairFlags = knotPairFlags indexOrder := by
  decide +kernel

private def reference : Masks := (0,0,8)

private theorem reference_unit : jonesCoefficient (braid reference) = oneCoefficient :=
  jonesCoefficient_eq_one_of_isUnknot (isUnknot_of_replayed (by decide +kernel : reference ∈ replayedMasks))

private theorem reference_oppositePairs : oppositePairCount pairFlags ((word reference).map Crossing.sign) = 70 := by
  decide +kernel

/-- The second Jones moment for any signing of the six-pass order is
forty-eight times the deviation from seventy flagged opposite-sign pairs. -/
theorem jonesSecondMoment_eq_oppositePairs (w : BraidWord 4) (order : w.map Crossing.index = indexOrder) :
    jonesSecondMoment ⟨4,w⟩ = 48 * ((oppositePairCount pairFlags (w.map Crossing.sign) : Int) - 70) := by
  have same := order.trans (word_indices reference).symm
  have knot : IsKnot ⟨4,w⟩ := by
    change componentCount (w.map fun c => (c.index,Routing.crossed)) = 1
    rw [ClosurePermutation.componentCount_eq_cycleCount, same, ← ClosurePermutation.componentCount_eq_cycleCount]
    exact isKnot reference
  have difference := jonesSecondMoment_sub_eq_oppositePairCount same knot
  change jonesSecondMoment ⟨4,w⟩ - jonesSecondMoment (braid reference) = _ at difference
  rwa [jonesSecondMoment_of_unit reference_unit, Int.sub_zero, order, ← pairFlags_eq,
    reference_oppositePairs] at difference

/-- A unit-Jones signing of the six-pass order has exactly seventy
opposite-sign pairs whose double deletion leaves a knot. -/
theorem unit_requires_seventy_oppositePairs {w : BraidWord 4}
    (order : w.map Crossing.index = indexOrder) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    oppositePairCount pairFlags (w.map Crossing.sign) = 70 := by
  have moment := jonesSecondMoment_eq_oppositePairs w order
  rw [jonesSecondMoment_of_unit unit] at moment
  omega

end Jones.FiveStrandSixPass
