import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings634 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,m 1,m 0,m 2,m 2,p 1,p 0,p 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 6, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 1,
     .braid 0 0 1, .cycle 4, .braid 0 0 0, .cycle 10, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2,
     .cancel 0 1]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,m 2,m 2,m 2,m 1,p 0,m 1,p 2],
    [.flype 6 3 6 false, .fixed 3 [.cycle 7, .cycle 5,.exposeCycle 1,.cycle 12, .cycle 1,.cycle
     2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .insert 2 .negative, .cycle
     11,.cycle 4,.insert 2 .negative,.cycle 13, .cycle 5,.cancel 0 0, .cycle 9,.braid 0 0 0,.cycle
     2,.exposeCycle 1,.cycle 14,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 12, .cycle 5,.braid 0 0
     0,.cycle 2,.cancel 0 0,.cycle 11, .cycle 7,.exposeCycle 1,.cycle 12,.cycle 1,.braid 0 0 0,.cycle
     12,.cycle 3,.cancel 0 0,.cycle 8,.cycle 2,.exposeCycle 1,.cycle 10,.cycle 9]]),
   ([p 0,p 0,p 0,p 0,p 1,m 0,p 2,m 1,p 0,m 1,m 2,m 2,m 2],
    [.fixed 3 [.cycle 5,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle
     13,.braid 0 0 0, .cycle 3,.cancel 0 0, .insert 2 .negative, .cycle 11,.cycle 4,.insert 2
     .negative,.cycle 13, .cycle 5,.cancel 0 0, .cycle 9,.braid 0 0 0,.cycle 2,.exposeCycle 1,.cycle
     14,.cycle 13,.cycle 3,.braid 0 0 0,.cycle 12, .cycle 5,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle
     11, .cycle 7,.exposeCycle 1,.cycle 12,.cycle 1,.braid 0 0 0,.cycle 12,.cycle 3,.cancel 0
     0,.cycle 8,.cycle 2,.exposeCycle 1,.cycle 10,.cycle 9]]),
   ([p 0,p 0,p 0,p 0,p 0,p 1,m 0,m 2,m 2,m 2,p 1,m 2,m 1],
    [.flype 0 5 6 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 2,m 2,m 2,m 1],
    [.flype 0 5 6 true, .fixed 3 [.braid 0 0 0, .cycle 12, .cancel 0 0]])]

private theorem shortenings634_checked : checkShorteningTable shortenings634 = true := by
  decide +kernel

def finish634 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings634 w

theorem finish634_sound (w : BraidWord 3) (accepted : finish634 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings634 shortenings634_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
