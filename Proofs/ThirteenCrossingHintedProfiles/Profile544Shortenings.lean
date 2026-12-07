import Proofs.ThirteenCrossingHintedProfiles.Profile544Replay0

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings544 : ShorteningTable 3 :=
  shortenings544_0

private theorem shortenings544_checked : checkShorteningTable shortenings544 = true := by
  exact shortenings544_0_checked

def finish544 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings544 w

theorem finish544_sound (w : BraidWord 3) (accepted : finish544 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings544 shortenings544_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
