import Proofs.ThirteenCrossingHintedProfiles.Profile643Replay0

namespace Jones.ThirteenCrossing.HintedProfiles

private def shortenings643 : ShorteningTable 3 :=
  shortenings643_0

private theorem shortenings643_checked : checkShorteningTable shortenings643 = true := by
  exact shortenings643_0_checked

def finish643 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings643 w

theorem finish643_sound (w : BraidWord 3) (accepted : finish643 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings643 shortenings643_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
