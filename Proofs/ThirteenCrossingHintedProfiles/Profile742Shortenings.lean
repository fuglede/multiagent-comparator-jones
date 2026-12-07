import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 3) : Crossing 3 := ⟨i,.positive⟩
private def m (i : Fin 3) : Crossing 3 := ⟨i,.negative⟩

private def shortenings742 : ShorteningTable 3 :=
  [([p 0,p 0,p 0,p 1,m 2,m 1,m 0,m 0,m 1,p 0,p 0,p 1,m 2],
    [.fixed 3 [.cycle 7, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,p 1,m 0,m 0,m 1,m 0,p 2,m 1,p 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,m 1,m 0,m 0,m 1,m 0,m 0,p 1,p 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 0,m 1,p 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,m 0,p 1,m 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 1,p 0,p 0,m 1,m 0,m 0,m 1,m 0,m 2,p 1,m 2],
    [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 2,m 1,p 0,m 1,p 0,m 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 1,m 0,p 2,m 1,p 0,p 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,m 1,m 0,p 2,m 1,p 0,p 2,p 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,p 1,p 0,p 2,m 1,m 0,p 2,m 1],
    [.fixed 3 [.cycle 5,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 2,.exposeCycle 1,.cycle 12, .cycle 1,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 8,.cycle 2,.insert 1 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,.cycle 2,.insert 0 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0, .cycle 10,.cycle 1,.braid 0 0 0,.cycle 12, .cycle 1,.cycle 2,.cancel 0 0,.cycle 9]]),
   ([p 0,p 0,p 0,m 1,m 0,m 0,p 1,p 0,p 2,m 1,m 0,p 2,m 1],
    [.fixed 3 [.cycle 5, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,m 0,m 0,m 1,m 0,m 2,p 1,m 0,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 0,m 0,m 0,p 1,p 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 9, .cancel 0 3]]),
   ([p 0,p 0,p 0,p 1,p 0,m 2,p 1,m 0,m 0,m 0,p 1,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,p 0,p 0,m 2,p 1,m 0,m 0,m 2,m 1,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,p 0,p 0,m 1,m 0,m 0,m 2,p 1,m 2,m 1],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 1,p 0,p 0,m 1,m 0,m 0,m 1,m 2,p 1,m 2],
    [.fixed 3 [.cycle 2, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0]]),
   ([p 0,p 0,p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 0,m 1,m 2,m 1],
    [.fixed 3 [.cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]])]

private theorem shortenings742_checked : checkShorteningTable shortenings742 = true := by
  decide +kernel

def finish742 (w : BraidWord 3) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings742 w

theorem finish742_sound (w : BraidWord 3) (accepted : finish742 w = true)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings742 shortenings742_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
