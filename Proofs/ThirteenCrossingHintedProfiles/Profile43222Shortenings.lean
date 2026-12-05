import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path43222_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 12, .braid 0 0 0], .exchange 1 8 true, .fixed 5 [.braid
   0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 3]]

private def path43222_1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 11, .braid 1 1 1], .exchange 1 8 true, .fixed 5 [.braid
   0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 3]]

private def path43222_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 10, .braid 2 2 2], .exchange 1 8 true, .fixed 5 [.braid
   0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 3]]

private def path43222_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 1, .braid 0 0 0, .cycle 9, .braid 3 3 3], .exchange 1 9 true, .fixed 5 [.braid
   0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .cancel 0 2]]

private def path43222_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0], .flype 10 2 4 true, .fixed 5 [.exposeCycle 6, .exposeCycle 6,
   .cycle 5, .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid 0 0
   0], .trim 1 true]

private def path43222_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0], .flype 10 2 4 true, .fixed 5 [.exposeCycle 6, .cycle 5,
   .braid 0 0 0, .cycle 11, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim
   1 true]

private def path43222_6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0], .flype 8 2 4 true, .fixed 5 [.cycle
   3, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path43222_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2,
   .cancel 0 0]]

private def path43222_8 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]

private def path43222_9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .braid 0 1 1, .cycle 2,
   .cancel 0 1]]

private def path43222_10 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 11, .cancel 0 1]]

private def path43222_11 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 10, .cancel 0 2]]

private def path43222_12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 9, .braid 0 2 2, .cycle 2,
   .cancel 0 2]]

private def path43222_13 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 8, .braid 0 3 3, .cycle 2,
   .cancel 0 3]]

private def path43222_14 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 9, .cancel 0 3]]

private def shortenings43222 : ShorteningTable 5 :=
  [([p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 1,p 0,m 1,m 4,p 3,m 2], path43222_0),
   ([p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 0,m 1,m 4,p 3,m 2,m 4], path43222_1),
   ([p 0,p 0,m 1,m 0,m 2,m 1,p 0,m 1,m 4,p 3,m 2,m 4,p 3], path43222_2),
   ([p 0,p 0,m 1,m 0,m 2,m 1,p 0,m 1,p 3,m 2,m 4,p 3,m 4], path43222_3),
   ([p 0,p 0,m 1,p 0,m 1,m 0,m 4,p 3,m 2,m 1,m 4,p 3,m 2], path43222_4),
   ([p 0,p 0,m 1,p 0,m 1,m 0,p 3,m 2,m 1,m 4,p 3,m 2,m 4], path43222_5),
   ([p 0,p 0,m 1,p 0,m 1,m 0,m 2,m 1,m 4,p 3,m 2,m 4,p 3], path43222_6),
   ([p 0,p 0,m 1,p 0,m 1,m 0,m 2,m 1,p 3,m 2,m 4,p 3,m 4], path43222_6),
   ([p 0,p 0,p 0,m 1,m 0,p 4,m 3,m 2,m 1,p 4,m 3,m 2,p 1], path43222_7),
   ([p 0,p 0,p 0,p 1,m 0,m 4,p 3,m 2,m 1,m 4,p 3,p 2,m 1], path43222_8),
   ([p 0,p 0,p 0,m 1,m 0,p 4,m 3,m 2,p 1,p 4,m 3,p 2,m 1], path43222_8),
   ([p 0,p 0,p 0,p 1,m 0,m 4,p 3,p 2,m 1,m 4,p 3,m 2,m 1], path43222_8),
   ([p 0,p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,p 4,m 3,m 2,m 1], path43222_8),
   ([p 0,p 0,p 0,p 1,m 0,p 4,m 3,m 2,p 1,p 4,m 3,m 2,m 1], path43222_8),
   ([p 0,p 0,p 0,p 1,p 0,p 4,m 3,m 2,m 1,p 4,m 3,m 2,m 1], path43222_8),
   ([p 0,p 0,p 0,m 1,m 0,m 3,m 2,m 1,p 4,m 3,m 2,p 1,p 4], path43222_9),
   ([p 0,p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,p 2,m 1,p 4], path43222_10),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 2,p 1,p 4,m 3,m 2,m 1,p 4], path43222_10),
   ([p 0,p 0,p 0,p 1,m 0,m 3,m 2,p 1,p 4,m 3,m 2,m 1,p 4], path43222_10),
   ([p 0,p 0,p 0,p 1,p 0,m 3,m 2,m 1,p 4,m 3,m 2,m 1,p 4], path43222_10),
   ([p 0,p 0,p 0,p 1,m 0,p 3,m 2,m 1,m 4,p 3,p 2,m 1,m 4], path43222_10),
   ([p 0,p 0,p 0,p 1,m 0,p 3,p 2,m 1,m 4,p 3,m 2,m 1,m 4], path43222_10),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,p 2,m 1,m 4,p 3], path43222_11),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,m 4,p 3,m 2,m 1,m 4,p 3], path43222_11),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 2,p 1,p 4,m 3], path43222_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,m 1,p 4,m 3], path43222_11),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 2,m 1,p 4,m 3], path43222_11),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,p 4,m 3,m 2,m 1,p 4,m 3], path43222_11),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 2,m 1,p 4,m 3], path43222_11),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 1,p 4,m 3,p 4], path43222_13),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 1,p 4,m 3,p 4], path43222_14),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,m 1,p 4,m 3,p 4], path43222_14),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 2,m 1,p 4,m 3,p 4], path43222_14),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,m 1,p 4,m 3,p 4], path43222_14),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,m 1,m 4,p 3,m 4], path43222_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 2,m 1,m 4,p 3,m 4], path43222_14)]

private theorem shortenings43222_checked : checkShorteningTable shortenings43222 = true := by
  decide +kernel

def finish43222 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings43222 w

theorem finish43222_sound (w : BraidWord 5) (accepted : finish43222 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings43222 shortenings43222_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
