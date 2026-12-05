import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings733 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,p 0,p 1,m 2,m 2,p 1,m 0,m 0,m 0,p 1,p 2],
    [.flype 5 2 7 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,p 1,m 2,m 2,p 1,m 0,m 0,m 0,m 1,p 2],
    [.flype 5 2 7 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,p 2,p 2,m 1,m 0,m 0,m 0,p 1,m 2],
    [.flype 5 2 7 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,p 2,p 2,m 1,m 0,m 0,m 0,m 1,m 2],
    [.flype 5 2 7 false, .fixed 3 [.cycle 12, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,m 1,m 0,m 0,m 0,p 1,p 2,p 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,m 1,m 2,m 1,m 0,m 0,m 0,m 1,p 2,p 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,p 1,p 2,p 1,m 0,m 0,m 0,p 1,m 2,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,p 0,p 1,p 2,p 1,m 0,m 0,m 0,m 1,m 2,m 2],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 8, .cancel 0 4]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,m 2,m 1,p 0,p 0,p 1,p 2],
    [.fixed 3 [.cycle 10, .braid 0 0 1, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,p 2,m 1,m 0,m 0,p 1,p 2],
    [.fixed 3 [.cycle 10, .braid 0 0 1, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 2,m 2,m 1,m 0,m 0,p 1,p 2],
    [.fixed 3 [.cycle 10, .braid 0 0 1, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,m 2,p 1,p 0,p 0,p 1,m 2],
    [.fixed 3 [.cycle 10, .braid 0 0 1, .cycle 11, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,p 2,m 1,m 0,m 0,m 1,m 2],
    [.fixed 3 [.cycle 10, .braid 0 0 1, .cycle 11, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 0,p 2,p 1,m 0,m 0,m 1,m 0,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 6, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 0,p 2,p 2,m 1,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,m 1,m 0,m 0,p 1,p 2,p 2],
    [.fixed 3 [.cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,m 1,m 0,m 0,m 1,p 2,p 2],
    [.fixed 3 [.cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,p 1,p 0,p 0,p 1,m 2,m 2],
    [.fixed 3 [.cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 2,m 1,p 0,p 0,p 1,m 2,m 2],
    [.fixed 3 [.cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,p 2,m 1,m 0,m 0,p 1,m 2,m 2],
    [.fixed 3 [.cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 0,p 2,m 1,p 2,p 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 2,m 1,p 0,p 0,m 1,m 2],
    [.fixed 3 [.cycle 3, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,p 2,p 2,m 1,m 0,m 0,m 1,m 2],
    [.fixed 3 [.cycle 10, .braid 0 0 1, .cycle 11, .braid 0 0 0, .cycle 10, .cancel 0 2]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 0,m 0,m 1,p 2,p 2],
    [.fixed 3 [.cycle 9, .braid 0 0 2, .cycle 11, .braid 0 0 0, .cycle 11, .cancel 0 1]]),
   ([p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 0,p 0,m 1,m 2,m 2],
    [.fixed 3 [.cycle 3,.braid 0 0 0,.cycle 12,.braid 0 0 0,.cycle 12,.braid 0 0 0,.cycle 12,.braid 0 0 0], .flype 11 2 8 false, .fixed 3 [.cycle 12,.braid 0 0 0,.cycle 9,.braid 0 0 2,.cycle 11,.braid 0 0 0,.cycle 2,.cancel 0 0]])]

private theorem shortenings733_checked : checkShorteningTable shortenings733 = true := by
  decide +kernel

def finish733 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings733 w

theorem finish733_sound (w : BraidWord 3) (accepted : finish733 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings733 shortenings733_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
