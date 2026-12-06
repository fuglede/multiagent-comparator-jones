import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings382 : ShorteningTable 3 :=
  [([p 0,p 0,p 1,p 1,m 0,p 1,p 1,m 2,p 1,m 2,m 1,m 1,m 1],
    [.fixed 3 [.cycle 8, .braid 0 0 0], .flype 12 2 3 false, .fixed 3 [.braid 0 0 0, .cycle 12,
     .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,m 2,p 1,p 1,p 1,m 2,m 1,m 1,m 1,m 1],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,p 0,m 1,m 1,m 1,m 2,p 1,m 2,p 1,p 1,p 1],
    [.fixed 3 [.cycle 6, .braid 0 0 0], .flype 2 2 11 false, .fixed 3 [.cycle 11, .braid 0 0 0,
     .cycle 2, .cancel 0 0]])]

private theorem shortenings382_checked : checkShorteningTable shortenings382 = true := by
  decide +kernel

def finish382 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings382 w

theorem finish382_sound (w : BraidWord 3) (accepted : finish382 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings382 shortenings382_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
