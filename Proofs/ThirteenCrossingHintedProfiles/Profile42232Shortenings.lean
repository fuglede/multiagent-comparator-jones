import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

private def path42232_0 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1
   true]

private def path42232_1 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 4, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid
   0 0 0, .cycle 6, .braid 0 0 5, .cycle 10, .braid 1 1 1, .cycle 10, .cancel 0 2]]

private def path42232_2 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .exposeCycle 5, .exposeCycle 5, .exposeCycle 5], .flype 0 3 4 true,
   .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 6, .cycle 12, .braid 0 0 0, .cycle 12,
   .braid 0 0 0], .trim 1 true]

private def path42232_3 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 9, .braid 0 0 5, .cycle 10, .braid 0 0 1, .cycle 10,
   .cancel 0 2]]

private def path42232_4 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .exposeCycle 5, .exposeCycle 5], .flype 0 3 4 true, .fixed 5 [.cycle
   2, .exposeCycle 3, .cycle 2, .braid 0 0 6, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0],
   .trim 1 true]

private def path42232_5 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 11, .braid 0 0 5, .cycle 10, .braid 0 0 1, .cycle 2, .braid 1 1 7], .trim 1
   false]

private def path42232_6 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 11, .braid 1 1 1], .trim 1
   true]

private def path42232_7 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .exposeCycle 5, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0],
   .flype 9 2 3 true, .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid
   0 0 0], .trim 1 true]

private def path42232_8 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .exposeCycle 5], .flype 0 3 4 true, .fixed 5 [.cycle 2, .exposeCycle
   3, .cycle 2, .braid 0 0 6, .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42232_9 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.exposeCycle 5, .cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 6,
   .cycle 12, .braid 0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42232_10 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 9, .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 9, .braid
   1 1 2], .flype 9 3 7 true, .fixed 5 [.cycle 7, .braid 0 0 4, .cycle 5, .braid 1 1 1, .cycle 10,
   .cancel 0 2]]

private def path42232_11 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 5, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0], .flype 9 2 3 true,
   .fixed 5 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1
   true]

private def path42232_12 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 10, .braid 2 2 2], .trim 1
   true]

private def path42232_13 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 9, .braid 3 3 3], .trim 1 true]

private def path42232_14 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 6, .cycle 12, .braid
   0 0 0, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42232_15 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 8, .braid 0 0 0], .flype 12 2 3 false, .flype 6 3 4 true, .fixed 5 [.cycle 2,
   .exposeCycle 3, .braid 4 4 4, .cycle 5, .braid 0 0 3, .cycle 2, .braid 0 1 2, .cycle 4, .braid 0
   0 0, .cycle 11, .cancel 0 1]]

private def path42232_16 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .braid 1 1 1, .cycle 5, .braid 0 0 6], .exchange 1 10 false, .fixed 5
   [.braid 0 0 0, .cycle 10, .cancel 0 2]]

private def path42232_17 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .braid 1 1 1, .cycle 5, .braid 0 0 6], .flype 3 3 4 true, .fixed 5 [.braid 0
   0 0, .cycle 7, .braid 1 1 4, .cycle 9, .braid 2 2 2, .cycle 10, .cancel 0 2]]

private def path42232_18 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0], .flype 9 2 3 true, .fixed 5 [.cycle
   2, .exposeCycle 2, .cycle 1, .braid 0 0 7, .cycle 12, .braid 0 0 0], .trim 1 true]

private def path42232_19 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 6, .braid 1 1 1, .cycle 7, .exposeCycle 6], .flype 11 2 9 false, .flype 1 3 4
   true, .fixed 5 [.braid 0 0 0, .cycle 7, .braid 2 2 4, .cycle 4, .braid 0 0 0, .cycle 5, .braid 2
   2 2, .cycle 10, .cancel 0 2]]

private def path42232_20 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.exposeCycle 7], .flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 2,
   .exposeCycle 3, .cycle 2, .braid 0 0 4, .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0 5, .cycle
   11, .braid 1 1 1], .trim 1 true]

private def path42232_21 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 12, .braid 0 0 0, .cycle 8, .braid 4 4 4], .trim 1 true]

private def path42232_22 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 2, .exposeCycle 3, .cycle 2,
   .braid 0 0 4, .cycle 9, .braid 0 0 2, .cycle 10, .cancel 0 2]]

private def path42232_23 : List BraidMarkovReplay.Edit :=
  [.fixed 5 [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 4,
   .braid 0 0 0], .flype 12 2 3 false, .fixed 5 [.braid 0 0 0, .cycle 12, .cancel 0 0]]

private def path42232_24 : List BraidMarkovReplay.Edit :=
  [.flype 0 3 4 true, .fixed 5 [.braid 0 0 0, .cycle 3, .exposeCycle 2, .exposeCycle 3, .cycle 2,
   .braid 0 0 4, .cycle 9, .braid 0 0 2, .cycle 4, .braid 0 0 5, .cycle 11, .braid 1 1 1], .trim 1
   true]

private def shortenings42232 : ShorteningTable 5 :=
  [([p 0,p 0,p 0,m 1,m 0,p 4,m 3,p 4,p 3,m 2,m 1,p 3,m 2], path42232_0),
   ([p 0,p 0,p 0,m 1,m 0,p 4,m 3,p 4,m 3,p 2,p 1,m 3,m 2], path42232_0),
   ([p 0,p 0,p 0,p 1,m 0,m 4,p 3,m 4,m 3,p 2,p 1,m 3,m 2], path42232_1),
   ([p 0,p 0,p 0,p 1,m 0,p 4,m 3,p 4,m 3,p 2,m 1,m 3,m 2], path42232_2),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 4,m 3,m 2,m 1,p 4,p 3,p 2], path42232_3),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 4,m 3,m 2,p 1,p 4,m 3,p 2], path42232_0),
   ([p 0,p 0,p 0,p 1,m 0,m 3,p 4,m 3,m 2,m 1,p 4,m 3,p 2], path42232_4),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 2,m 1,p 4,p 3,m 2], path42232_3),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 2,p 1,p 4,m 3,m 2], path42232_3),
   ([p 0,p 0,p 0,m 1,p 0,m 3,p 4,m 3,m 2,p 1,p 4,m 3,m 2], path42232_4),
   ([p 0,p 0,p 0,p 1,m 0,m 3,p 4,m 3,p 2,m 1,p 4,m 3,m 2], path42232_3),
   ([p 0,p 0,p 0,p 1,p 0,m 3,p 4,m 3,m 2,m 1,p 4,m 3,m 2], path42232_3),
   ([p 0,p 0,p 0,m 1,m 0,p 3,m 4,p 3,m 2,p 1,m 4,m 3,m 2], path42232_0),
   ([p 0,p 0,p 0,p 1,m 0,p 3,m 4,p 3,m 2,m 1,m 4,m 3,m 2], path42232_5),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 4,m 3,p 2,p 1,m 3,m 2,p 4], path42232_6),
   ([p 0,p 0,p 0,p 1,m 0,m 3,p 4,m 3,p 2,m 1,m 3,m 2,p 4], path42232_4),
   ([p 0,p 0,p 0,p 1,m 0,m 4,m 3,p 2,p 1,m 3,m 4,p 3,m 2], path42232_7),
   ([p 0,p 0,p 0,m 1,m 0,p 4,p 3,m 2,m 1,p 3,p 4,m 3,m 2], path42232_0),
   ([p 0,p 0,p 0,m 1,m 0,p 4,m 3,p 2,p 1,m 3,p 4,m 3,m 2], path42232_0),
   ([p 0,p 0,p 0,p 1,m 0,p 4,m 3,p 2,m 1,m 3,p 4,m 3,m 2], path42232_8),
   ([p 0,p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,p 4,m 3,p 2], path42232_0),
   ([p 0,p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,p 4,m 3,p 2], path42232_9),
   ([p 0,p 0,p 0,p 1,m 0,m 3,m 2,p 1,m 4,p 3,m 4,m 3,p 2], path42232_10),
   ([p 0,p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 4,m 3,p 4,p 3,m 2], path42232_0),
   ([p 0,p 0,p 0,m 1,m 0,p 3,m 2,m 1,p 3,p 4,m 3,m 2,p 4], path42232_6),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,p 4,m 3,m 2,p 4], path42232_6),
   ([p 0,p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,p 4,m 3,m 2,p 4], path42232_9),
   ([p 0,p 0,p 0,p 1,m 0,m 3,p 2,p 1,m 3,m 4,p 3,m 2,m 4], path42232_11),
   ([p 0,p 0,p 0,m 1,m 0,m 3,m 2,p 1,p 4,m 3,p 2,m 3,p 4], path42232_12),
   ([p 0,p 0,p 0,p 1,m 0,m 3,m 2,m 1,p 4,m 3,p 2,m 3,p 4], path42232_9),
   ([p 0,p 0,p 0,m 1,m 0,m 3,p 2,p 1,m 3,m 2,p 4,m 3,p 4], path42232_13),
   ([p 0,p 0,p 0,p 1,m 0,m 3,p 2,m 1,m 3,m 2,p 4,m 3,p 4], path42232_9),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 4,m 3,p 4,p 3,m 2,p 3], path42232_6),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 4,m 3,p 2,m 3], path42232_6),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 4,m 3,p 2,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 4,p 3,m 4,m 3,p 2,m 3], path42232_15),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 4,m 3,p 2,p 4,p 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 4,m 3,m 2,p 4,p 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,m 3,p 4,m 3,m 2,p 4,p 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,p 3], path42232_12),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 4,p 3,p 2,m 4,p 3], path42232_16),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,p 3], path42232_12),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 4,p 3,m 2,m 4,p 3], path42232_16),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3], path42232_16),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 4,p 3,m 2,m 4,p 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 4,m 3,p 2,p 4,m 3], path42232_12),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 4,m 3,p 2,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 4,m 3,m 2,p 4,m 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,m 3,p 4,m 3,m 2,p 4,m 3], path42232_12),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 3,p 4,m 3,m 2,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,m 3,p 4,m 3,m 2,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,m 3,p 4,m 3,m 2,p 4,m 3], path42232_12),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 3,m 4,p 3,p 2,m 4,m 3], path42232_17),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,p 3,m 4,p 3,m 2,m 4,m 3], path42232_12),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,p 3,m 4,p 3,m 2,m 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 4,p 3,m 2,m 4,m 3], path42232_18),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 4,p 3,m 2,m 4,m 3], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,p 4,p 3,m 2,p 3,p 4], path42232_12),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 4,m 3,p 2,m 3,p 4], path42232_12),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 4,m 3,p 2,m 3,p 4], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,p 3,m 4,m 3,p 2,m 3,m 4], path42232_19),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 4,m 3,p 2,m 3,m 4,p 3], path42232_20),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 4,p 3,m 2,p 3,p 4,m 3], path42232_13),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,p 4,m 3,p 2,m 3,p 4,m 3], path42232_13),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,p 4,m 3,p 2,m 3,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 4,m 3,p 4,p 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,p 4,m 3,p 4,p 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,m 2,m 4,p 3,m 4,p 3], path42232_21),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 3,m 2,m 4,p 3,m 4,p 3], path42232_14),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,p 2,p 4,m 3,p 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,p 4,m 3,p 4,m 3], path42232_21),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,p 4,m 3,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,m 1,m 0,p 2,m 1,p 3,m 2,p 4,m 3,p 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,m 3,m 2,p 4,m 3,p 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,m 3,m 2,p 4,m 3,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,m 3,m 2,p 4,m 3,p 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,m 3,m 2,p 4,m 3,p 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,p 3,p 2,m 4,p 3,m 4,m 3], path42232_21),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,p 3,p 2,m 4,p 3,m 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 2,m 4,p 3,m 4,m 3], path42232_22),
   ([p 0,p 0,p 0,m 1,m 0,p 2,p 1,p 3,m 2,m 4,p 3,m 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,p 0,m 2,p 1,p 3,m 2,m 4,p 3,m 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,p 2,m 1,p 3,m 2,m 4,p 3,m 4,m 3], path42232_14),
   ([p 0,p 0,p 0,p 1,p 0,m 2,m 1,p 3,m 2,m 4,p 3,m 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,m 4,p 3,m 4,m 3], path42232_21),
   ([p 0,p 0,p 0,p 1,m 0,p 2,p 1,m 3,m 2,m 4,p 3,m 4,m 3], path42232_23),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,m 3,m 2,m 4,p 3,m 4,m 3], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,m 1,p 3,m 2,p 3,p 4,m 3,p 4], path42232_21),
   ([p 0,p 0,p 0,m 1,m 0,m 2,p 1,m 3,p 2,m 3,p 4,m 3,p 4], path42232_21),
   ([p 0,p 0,p 0,p 1,m 0,m 2,m 1,m 3,p 2,m 3,p 4,m 3,p 4], path42232_14),
   ([p 0,p 0,p 0,p 1,m 0,m 2,p 1,m 3,p 2,m 3,m 4,p 3,m 4], path42232_24)]

private theorem shortenings42232_checked : checkShorteningTable shortenings42232 = true := by
  decide +kernel

def finish42232 (w : BraidWord 5) : Bool :=
  cyclicCancelShortens w || listedShortening shortenings42232 w

theorem finish42232_sound (w : BraidWord 5) (accepted : finish42232 w = true)
    (knot : IsKnot ⟨5,w⟩) (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) : IsUnknot ⟨5,w⟩ := by
  rcases Bool.or_eq_true_iff.mp accepted with cancellation | listed
  · exact cyclicCancelShortens_sound w cancellation knot unit
  · exact listedShortening_sound shortenings42232 shortenings42232_checked w listed knot unit

end Jones.ThirteenCrossing.HintedProfiles
