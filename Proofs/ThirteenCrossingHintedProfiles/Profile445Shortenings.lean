import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings445 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,m 1,m 2,p 1,m 2,m 2,p 1,m 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,m 1,m 2,m 1,m 1,m 0,p 2,p 2,m 1,p 2,p 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 9, .cancel 0 3]])]

private theorem shortenings445_checked : checkShorteningTable shortenings445 = true := by
  decide +kernel

def finish445 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings445 w

theorem finish445_sound (w : BraidWord 3) (accepted : finish445 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings445 shortenings445_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
