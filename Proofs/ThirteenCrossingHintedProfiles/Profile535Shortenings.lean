import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings535 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,p 0,m 1,m 2,p 1,p 0,m 2,m 2,p 1,m 2,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 2,m 2,m 2,m 2,m 1],
    [.flype 0 4 5 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]])]

private theorem shortenings535_checked : checkShorteningTable shortenings535 = true := by
  decide +kernel

def finish535 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings535 w

theorem finish535_sound (w : BraidWord 3) (accepted : finish535 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings535 shortenings535_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
