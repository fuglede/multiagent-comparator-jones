import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path42322_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 3, .cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0
   0], .trim 1 true]

private def path42322_1 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 5 true, .fixed 5 [.exposeCycle 6, .cycle 2, .exposeCycle 4, .cycle 1, .exposeCycle 3,
   .cycle 2, .braid 0 0 4, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42322_2 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 5 true, .fixed 5 [.cycle 2, .exposeCycle 4, .cycle 1, .exposeCycle 3, .cycle 2,
   .braid 0 0 4, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42322_3 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 5 true, .fixed 5 [.cycle 3, .exposeCycle 3, .cycle 2, .braid 0 0 5, .cycle 12, .braid
   0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42322_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1
   true]

private def path42322_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .exposeCycle 5, .exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2,
   .braid 1 1 5, .cycle 1, .braid 0 0 5, .cycle 1, .braid 0 0 5], .trim 1 true]

private def path42322_6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle
   1, .braid 0 0 5, .cycle 1, .braid 0 0 5], .trim 1 true]

private def path42322_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1
   true]

private def path42322_8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 6, .cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0
   5, .cycle 1, .braid 0 0 5], .trim 1 true]

private def path42322_9 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 4, .braid 1 1 1, .cycle 2, .braid 1 1 5, .cycle 1, .braid 0 0 5, .cycle 1,
   .braid 0 0 5], .trim 1 true]

private def path42322_10 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1
   true]

private def path42322_11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]

private def path42322_12 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.exposeCycle 5, .exposeCycle 5, .cycle 2, .exposeCycle 3, .cycle 2,
   .braid 0 0 6, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42322_13 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.exposeCycle 5, .cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 6,
   .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42322_14 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 6, .cycle 12, .braid
   0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def shortenings42322 : ShorteningTable 5 :=
  [([p 0,p 0,p 0,m 2,m 1,m 0,p 3,m 2,m 1,m 4,p 3,m 2,m 4], path42322_0),
   ([p 0,p 0,p 0,p 2,m 1,m 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3], path42322_0),
   ([p 0,p 0,p 0,m 2,m 1,p 0,p 4,m 3,m 2,p 1,m 2,p 4,m 3], path42322_1),
   ([p 0,p 0,p 0,m 2,m 1,p 0,m 3,m 2,p 1,m 2,p 4,m 3,p 4], path42322_2),
   ([p 0,p 0,p 0,p 2,m 1,m 0,p 3,m 2,p 1,m 2,m 4,p 3,m 4], path42322_0),
   ([p 0,p 0,p 0,m 2,p 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,p 3], path42322_3),
   ([p 0,p 0,p 0,m 2,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3], path42322_0),
   ([p 0,p 0,p 0,m 2,p 1,p 0,m 2,m 1,m 3,m 2,p 4,m 3,p 4], path42322_0),
   ([p 0,p 0,p 0,m 2,p 1,m 0,m 2,m 1,p 3,p 2,m 4,p 3,m 4], path42322_3),
   ([p 0,p 0,p 0,m 1,m 0,m 4,p 3,p 2,m 4,p 3,m 2,p 1,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,p 0,p 4,m 3,m 2,p 4,m 3,m 2,p 1,m 2], path42322_5),
   ([p 0,p 0,p 0,m 1,p 0,m 3,m 2,p 4,m 3,m 2,p 1,m 2,p 4], path42322_6),
   ([p 0,p 0,p 0,m 1,m 0,p 3,p 2,m 4,p 3,m 2,p 1,m 2,m 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 2,m 1,m 4,p 3,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,p 3,m 2,m 2,m 1,m 4,p 3,m 2,m 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 4,m 3,m 2,p 1,p 4,m 3,p 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 4,m 3,p 2,m 1,p 4,m 3,p 2], path42322_4),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 4,m 3,m 2,m 1,p 4,m 3,p 2], path42322_8),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 4,p 3,p 2,p 1,m 4,p 3,m 2], path42322_4),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 4,p 3,p 2,m 1,m 4,p 3,m 2], path42322_8),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 4,m 3,m 2,p 1,p 4,m 3,m 2], path42322_8),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 4,m 3,m 2,m 1,p 4,m 3,m 2], path42322_4),
   ([p 0,p 0,p 0,p 1,p 0,m 2,p 4,m 3,m 2,m 1,p 4,m 3,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 3,m 2,p 1,p 4,m 3,p 2,p 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 3,p 2,m 1,p 4,m 3,p 2,p 4], path42322_7),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 3,m 2,m 1,p 4,m 3,p 2,p 4], path42322_9),
   ([p 0,p 0,p 0,m 1,p 0,m 2,m 3,m 2,p 1,p 4,m 3,m 2,p 4], path42322_9),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 3,m 2,m 1,p 4,m 3,m 2,p 4], path42322_7),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 3,m 2,m 1,p 4,m 3,m 2,p 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 3,p 2,p 1,m 4,p 3,m 2,m 4], path42322_7),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 3,p 2,m 1,m 4,p 3,m 2,m 4], path42322_9),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 4,p 3,m 2,p 1,m 2,m 4,p 3], path42322_10),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 4,m 3,m 2,p 1,m 2,p 4,m 3], path42322_8),
   ([p 0,p 0,p 0,m 1,p 0,m 2,m 3,m 2,p 1,m 2,p 4,m 3,p 4], path42322_9),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 3,m 2,p 1,m 2,m 4,p 3,m 4], path42322_11),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 2,m 1,m 4,p 3,m 2,m 4,p 3], path42322_10),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 2,m 1,p 3,m 2,m 4,p 3,m 4], path42322_11),
   ([p 0,p 0,p 0,m 1,m 0,m 4,p 3,m 2,m 1,m 4,p 3,m 2,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,p 3,m 2,m 1,m 4,p 3,m 2,m 2,m 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 4,p 3,m 2,p 1,m 2,m 4,p 3,p 2], path42322_4),
   ([p 0,p 0,p 0,m 1,p 0,p 4,m 3,m 2,p 1,m 2,p 4,m 3,m 2], path42322_12),
   ([p 0,p 0,p 0,m 1,p 0,m 3,m 2,p 1,m 2,p 4,m 3,m 2,p 4], path42322_13),
   ([p 0,p 0,p 0,m 1,m 0,p 3,m 2,p 1,m 2,m 4,p 3,p 2,m 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,p 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 4,p 3,p 2,m 4,p 3,m 2], path42322_4),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 4,p 3,p 2,m 4,p 3,m 2], path42322_14),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,p 4,m 3,p 2,p 4,m 3,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,p 4,m 3,m 2,p 4,m 3,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,p 4,m 3,m 2,p 4,m 3,m 2], path42322_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,p 4,m 3,m 2,p 4,m 3,m 2], path42322_14),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,p 4,m 3,m 2,p 4,m 3,m 2], path42322_4),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 4,m 3,p 2,p 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 2,p 4,m 3,m 2,p 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,p 4,m 3,m 2,p 4], path42322_7),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,p 4,m 3,m 2,p 4], path42322_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,m 2,p 4], path42322_14),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,p 4,m 3,m 2,p 4], path42322_7),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 2,m 4,p 3,m 2,m 4], path42322_7),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,m 4,p 3,m 2,m 4], path42322_14),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 4,p 3,m 2,m 2,m 4,p 3], path42322_10),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,m 2,m 4,p 3,m 4], path42322_11),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 2,m 4,p 3,p 2,m 4,p 3], path42322_10),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 2,p 4,m 3,m 2,p 4,m 3], path42322_14),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 2,m 3,m 2,p 4,m 3,p 4], path42322_14),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 2,p 3,p 2,m 4,p 3,m 4], path42322_11)]

private theorem shortenings42322_checked : checkShorteningTable shortenings42322 = true := by
  decide +kernel

def finish42322 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings42322 w

theorem finish42322_sound (w : BraidWord 5) (accepted : finish42322 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings42322 shortenings42322_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
