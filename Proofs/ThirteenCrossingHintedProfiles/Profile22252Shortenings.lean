import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path22252_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 10,.cycle 2,.insert 3 .positive,.cycle 13,.braid 0 0 0, .cycle 3,.cancel 0 0,
   .cycle 2,.exposeCycle 1,.cycle 12, .cycle 1,.insert 1 .negative, .cycle 13,.insert 2 .negative,
   .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 13,.exposeCycle 1,.cycle 14, .cycle
   1,.insert 1 .negative, .cycle 17,.insert 0 .negative,.cycle 2,.cycle 18,.insert 1
   .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle 20,.insert 3 .negative,.cycle
   5,.cycle 21,.insert 4 .negative,.cycle 6,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 26,.cycle
   6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle
   25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle
   19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle
   22,.exposeCycle 1,.cycle 26,.cycle 5,.cycle 23,.braid 0 0 0,.cycle 4,.cycle 20,.exposeCycle
   1,.cycle 26,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 6,.cycle 23,.exposeCycle 1,.cycle 26,.cycle
   4,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
   20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 6,.cycle 17,.exposeCycle
   1,.cycle 26,.cycle 10,.cycle 18,.braid 0 0 0,.cycle 9,.cycle 20,.exposeCycle 1,.cycle 26,.cycle
   7,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 16,.exposeCycle 1,.cycle 26,.cycle
   11,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle 18,.braid 0 0 0,.cycle 9,.cycle
   20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 15,.exposeCycle 1,.cycle 26,.cycle 12,.cycle
   16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle
   18,.braid 0 0 0,.cycle 9,.cycle 14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 15,.exposeCycle
   1,.cycle 26,.cycle 12,.cycle 16,.braid 0 0 0,.cycle 11,.cycle 18,.exposeCycle 1,.cycle 26,.cycle
   9,.cycle 13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 26,.cycle
   13,.cycle 15,.braid 0 0 0,.cycle 12,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle
   10,.braid 0 0 0,.cycle 17,.cycle 12,.cancel 0 0,.cycle 13,.cycle 11,.cancel 0 0,.cycle 12,.cycle
   11,.insert 1 .negative,.cycle 14,.cycle 12,.insert 2 .negative,.cycle 15,.cycle 13,.insert 3
   .negative,.cycle 16,.cycle 14,.insert 4 .negative,.cycle 17,.cycle 9,.exposeCycle 1,.cycle
   30,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 6,.braid 0 0 0,.cycle 25,.cycle 8,.cancel
   0 0,.cycle 21,.cycle 7,.cancel 0 0,.cycle 20,.cycle 7,.insert 1 .negative,.cycle 22,.cycle
   8,.insert 2 .negative,.cycle 23,.cycle 9,.insert 3 .negative,.cycle 24,.cycle 10,.insert 4
   .negative,.cycle 25,.cycle 5,.braid 0 0 0,.cycle 30,.cycle 7,.exposeCycle 1,.cycle 34,.cycle
   28,.cycle 8,.exposeCycle 1,.cycle 34,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle
   26,.cycle 4,.cancel 0 0,.cycle 29,.cycle 3,.cancel 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle
   27,.cycle 1,.cancel 0 0,.cycle 26,.cancel 0 0,.cycle 1], .trim 24 true, .fixed 4 [.cycle
   24,.insert 3 .positive,.cycle 2,.cycle 25,.insert 2 .positive,.cycle 3,.cycle 26,.insert 1
   .positive,.cycle 4,.cycle 27,.insert 0 .positive,.cycle 5,.cycle 28,.cycle 27,.exposeCycle
   1,.cycle 31,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 29,.braid 0 0 0,.cycle
   3,.cycle 26,.braid 0 0 0,.cycle 6,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle
   28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 26,.braid 0 0 0,.cycle 6,.cycle 24,.braid 0 0
   0,.cycle 8,.cycle 29,.exposeCycle 1,.cycle 31,.cycle 3,.cycle 28,.exposeCycle 1,.cycle 31,.cycle
   4,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 31,.cycle 5,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle
   25,.braid 0 0 0,.cycle 7,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 23,.braid 0 0
   0,.cycle 9,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 11,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.exposeCycle 1,.cycle 31,.cycle 8,.cycle
   20,.exposeCycle 1,.cycle 31,.cycle 12,.cycle 21,.braid 0 0 0,.cycle 11,.cycle 23,.exposeCycle
   1,.cycle 31,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 31,.cycle 13,.cycle 20,.braid 0 0 0,.cycle
   12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 18,.cancel 0 0,.cycle 12,.cycle
   17,.cancel 0 0,.cycle 11,.cycle 16,.cancel 0 0,.cycle 10,.cycle 11,.exposeCycle 1,.cycle
   25,.cycle 15,.cycle 12,.exposeCycle 1,.cycle 25,.cycle 14,.cycle 13,.braid 0 0 0,.cycle
   13,.cycle 10,.cancel 0 0,.cycle 14,.cycle 9,.cancel 0 0,.cycle 13,.cycle 8,.cancel 0 0,.cycle
   12,.cycle 3,.cancel 0 0,.cycle 15,.cycle 2,.cancel 0 0,.cycle 14,.cycle 1,.cancel 0 0,.cycle
   13,.cancel 0 0]]

private def path22252_1 : List BraidMarkovReplay.Edit :=
  [.exchange 7 11 false, .fixed 5 [.cycle 6, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11,
   .cancel 0 1]]

private def path22252_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .cancel 0 1]]

private def path22252_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 4, .braid 1 1 1, .cycle 5, .braid 0 0 0, .cycle 10, .cancel 0 2]]

private def path22252_4 : List BraidMarkovReplay.Edit :=
  [.exchange 6 10 false, .fixed 5 [.cycle 4, .braid 1 1 1, .cycle 5, .braid 0 0 0, .cycle 10,
   .cancel 0 2]]

private def path22252_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2,.exposeCycle 1,.cycle 12, .cycle 1,.insert 1 .negative, .cycle 13,.insert 2
   .negative, .cycle 1,.braid 0 0 0,.cycle 2,.cancel 0 0,.cycle 13, .cycle 13,.exposeCycle 1,.cycle
   14, .cycle 1,.insert 1 .negative, .cycle 17,.insert 0 .negative,.cycle 2,.cycle 18,.insert 1
   .negative,.cycle 3,.cycle 19,.insert 2 .negative,.cycle 4,.cycle 20,.insert 3 .negative,.cycle
   5,.cycle 21,.insert 4 .negative,.cycle 6,.cycle 22,.cycle 21,.exposeCycle 1,.cycle 26,.cycle
   6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle 1,.cycle 26,.cycle 3,.cycle
   25,.exposeCycle 1,.cycle 26,.cycle 2,.cycle 20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle
   21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 22,.braid 0 0 0,.cycle 5,.cycle 24,.exposeCycle
   1,.cycle 26,.cycle 3,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle 20,.exposeCycle 1,.cycle
   26,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 6,.cycle 23,.exposeCycle 1,.cycle 26,.cycle 4,.cycle
   18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
   20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 21,.braid 0 0 0,.cycle 6,.cycle 17,.exposeCycle
   1,.cycle 26,.cycle 10,.cycle 18,.exposeCycle 1,.cycle 26,.cycle 9,.cycle 19,.braid 0 0 0,.cycle
   8,.cycle 21,.exposeCycle 1,.cycle 26,.cycle 6,.cycle 16,.exposeCycle 1,.cycle 26,.cycle
   11,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 19,.exposeCycle 1,.cycle 26,.cycle 8,.cycle
   20,.exposeCycle 1,.cycle 26,.cycle 7,.cycle 15,.exposeCycle 1,.cycle 26,.cycle 12,.cycle
   16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.braid 0 0 0,.cycle 10,.cycle 19,.exposeCycle
   1,.cycle 26,.cycle 8,.cycle 14,.exposeCycle 1,.cycle 26,.cycle 13,.cycle 15,.exposeCycle
   1,.cycle 26,.cycle 12,.cycle 16,.exposeCycle 1,.cycle 26,.cycle 11,.cycle 17,.braid 0 0 0,.cycle
   10,.cycle 13,.exposeCycle 1,.cycle 26,.cycle 14,.cycle 14,.exposeCycle 1,.cycle 26,.cycle
   13,.cycle 15,.braid 0 0 0,.cycle 12,.cycle 17,.exposeCycle 1,.cycle 26,.cycle 10,.cycle
   10,.braid 0 0 0,.cycle 17,.cycle 12,.cancel 0 0,.cycle 13,.cycle 11,.cancel 0 0,.cycle 12,.cycle
   11,.insert 1 .negative,.cycle 14,.cycle 12,.insert 2 .negative,.cycle 15,.cycle 13,.insert 3
   .negative,.cycle 16,.cycle 14,.insert 4 .negative,.cycle 17,.cycle 9,.exposeCycle 1,.cycle
   30,.cycle 22,.cycle 10,.braid 0 0 0,.cycle 21,.cycle 12,.exposeCycle 1,.cycle 30,.cycle
   19,.cycle 13,.exposeCycle 1,.cycle 30,.cycle 18,.cycle 6,.braid 0 0 0,.cycle 25,.cycle 8,.cancel
   0 0,.cycle 21,.cycle 7,.cancel 0 0,.cycle 20,.cycle 7,.insert 1 .negative,.cycle 22,.cycle
   8,.insert 2 .negative,.cycle 23,.cycle 9,.insert 3 .negative,.cycle 24,.cycle 10,.insert 4
   .negative,.cycle 25,.cycle 5,.braid 0 0 0,.cycle 30,.cycle 7,.exposeCycle 1,.cycle 34,.cycle
   28,.cycle 8,.exposeCycle 1,.cycle 34,.cycle 27,.cycle 9,.exposeCycle 1,.cycle 34,.cycle
   26,.cycle 4,.cancel 0 0,.cycle 29,.cycle 3,.cancel 0 0,.cycle 28,.cycle 2,.cancel 0 0,.cycle
   27,.cycle 1,.cancel 0 0,.cycle 26,.cancel 0 0,.cycle 1], .trim 24 true, .fixed 4 [.cycle
   24,.insert 3 .positive,.cycle 2,.cycle 25,.insert 2 .positive,.cycle 3,.cycle 26,.insert 1
   .positive,.cycle 4,.cycle 27,.insert 0 .positive,.cycle 5,.cycle 28,.cycle 27,.exposeCycle
   1,.cycle 31,.cycle 5,.cycle 28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 29,.braid 0 0 0,.cycle
   3,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 27,.braid 0 0 0,.cycle 5,.cycle
   29,.exposeCycle 1,.cycle 31,.cycle 3,.cycle 25,.exposeCycle 1,.cycle 31,.cycle 7,.cycle
   26,.braid 0 0 0,.cycle 6,.cycle 28,.exposeCycle 1,.cycle 31,.cycle 4,.cycle 24,.braid 0 0
   0,.cycle 8,.cycle 26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 27,.exposeCycle 1,.cycle 31,.cycle
   5,.cycle 23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.braid 0 0 0,.cycle 8,.cycle
   26,.exposeCycle 1,.cycle 31,.cycle 6,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 24,.braid 0 0 0,.cycle 8,.cycle 21,.exposeCycle
   1,.cycle 31,.cycle 11,.cycle 22,.braid 0 0 0,.cycle 10,.cycle 24,.exposeCycle 1,.cycle 31,.cycle
   8,.cycle 20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle
   23,.exposeCycle 1,.cycle 31,.cycle 9,.cycle 19,.exposeCycle 1,.cycle 31,.cycle 13,.cycle
   20,.braid 0 0 0,.cycle 12,.cycle 22,.exposeCycle 1,.cycle 31,.cycle 10,.cycle 18,.cancel 0
   0,.cycle 12,.cycle 17,.cancel 0 0,.cycle 11,.cycle 16,.cancel 0 0,.cycle 10,.cycle
   11,.exposeCycle 1,.cycle 25,.cycle 15,.cycle 12,.exposeCycle 1,.cycle 25,.cycle 14,.cycle
   13,.braid 0 0 0,.cycle 13,.cycle 10,.cancel 0 0,.cycle 14,.cycle 9,.cancel 0 0,.cycle 13,.cycle
   8,.cancel 0 0,.cycle 12,.cycle 3,.cancel 0 0,.cycle 15,.cycle 2,.cancel 0 0,.cycle 14,.cycle
   1,.cancel 0 0,.cycle 13,.cancel 0 0]]

private def shortenings22252 : ShorteningTable 5 :=
  [([p 0,m 1,p 0,m 2,m 1,m 3,m 3,p 4,m 3,p 2,m 3,p 4,p 3], path22252_0),
   ([p 0,m 1,p 0,m 2,m 1,p 3,p 3,m 4,p 3,m 2,p 3,p 4,m 3], path22252_1),
   ([p 0,m 1,p 0,m 2,m 1,p 3,p 3,p 4,p 3,m 2,p 3,m 4,m 3], path22252_2),
   ([p 0,m 1,p 0,m 2,m 1,m 3,m 4,p 3,m 2,p 3,p 4,p 3,p 3], path22252_3),
   ([p 0,m 1,p 0,m 2,m 1,m 3,p 4,p 3,m 2,p 3,m 4,p 3,p 3], path22252_4),
   ([p 0,m 1,p 0,m 2,m 1,p 3,p 4,m 3,p 2,m 3,p 4,m 3,m 3], path22252_5)]

private theorem shortenings22252_checked : checkShorteningTable shortenings22252 = true := by
  decide +kernel

def finish22252 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings22252 w

theorem finish22252_sound (w : BraidWord 5) (accepted : finish22252 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings22252 shortenings22252_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
