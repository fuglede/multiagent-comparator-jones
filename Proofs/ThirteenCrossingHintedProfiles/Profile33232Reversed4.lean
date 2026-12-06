import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def reversed33232_4 : ShorteningTable 5 :=
  [([p 3, m 4, m 2, p 3, m 4, p 3, m 1, p 0, m 1, p 2, m 1, p 0, p 0],
    [.fixed 5 [.cycle 3, .insert 1 .negative, .cycle 1, .insert 0 .positive, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 4 .negative, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 1 .positive, .cycle 1, .insert 4 .negative, .cycle 1, .insert 0
      .positive, .cycle 1, .insert 0 .positive, .cycle 2, .exposeCycle 1, .cycle 37, .exposeCycle 1,
      .cycle 4, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 41, .braid 0 0 0, .cycle
      42, .cancel 0 0, .cycle 40, .exposeCycle 1, .cycle 39, .exposeCycle 1, .cycle 3, .insert 0
      .positive, .cycle 1, .insert 1 .positive, .cycle 43, .braid 0 0 0, .cycle 44, .cancel 0 0,
      .cycle 1, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 45, .braid 0 0 0, .cycle
      46, .cancel 0 0, .cycle 3, .cancel 0 0, .cycle 6, .insert 3 .positive, .cycle 1, .insert 4
      .positive, .cycle 45, .braid 0 0 0, .cycle 46, .cancel 0 0, .cycle 44, .exposeCycle 1, .cycle
      43, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 43,
      .exposeCycle 1, .cycle 4, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive,
      .cycle 47, .braid 0 0 0, .cycle 48, .cancel 0 0, .cycle 46, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 2, .exposeCycle 1, .insert 1 .positive, .cycle
      1, .insert 2 .positive, .cycle 49, .braid 0 0 0, .cycle 50, .cancel 0 0, .cycle 1, .insert 1
      .positive, .cycle 1, .insert 2 .positive, .cycle 51, .braid 0 0 0, .cycle 52, .cancel 0 0,
      .cycle 3, .cancel 0 0, .cycle 7, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 47, .cancel 0
      0, .cycle 3, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 49,
      .braid 0 0 0, .cycle 50, .cancel 0 0, .cycle 48, .exposeCycle 1, .cycle 47, .exposeCycle 1,
      .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 51, .braid 0 0 0, .cycle 52, .cancel
      0 0, .cycle 50, .exposeCycle 1, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 53,
      .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50, .exposeCycle 1, .cycle
      49, .exposeCycle 1, .cycle 6, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 53,
      .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .exposeCycle 1, .insert 1 .positive, .cycle 1,
      .insert 2 .positive, .cycle 55, .braid 0 0 0, .cycle 56, .cancel 0 0, .cycle 54, .cancel 0 0,
      .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 55, .braid 0 0 0, .cycle
      56, .cancel 0 0, .cycle 6, .exposeCycle 1, .cycle 53, .exposeCycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 1,
      .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel
      0 0, .cycle 58, .exposeCycle 1, .cycle 2, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 5, .cancel 0 0, .cycle 11, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0,
      .cycle 60, .exposeCycle 1, .cycle 59, .cancel 0 0, .cycle 2, .insert 4 .positive, .cycle 1,
      .insert 3 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .exposeCycle 1,
      .cycle 59, .cancel 0 0, .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 57, .exposeCycle 1,
      .cycle 57, .exposeCycle 1, .cycle 57, .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 4
      .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 1, .insert 3 .positive,
      .cycle 1, .insert 4 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62,
      .exposeCycle 1, .cycle 61, .exposeCycle 1, .cycle 1, .exposeCycle 1, .insert 2 .positive, .cycle
      1, .insert 3 .positive, .cycle 65, .braid 0 0 0, .cycle 66, .cancel 0 0, .cycle 6, .cancel 0 0,
      .cycle 16, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 65, .braid 0 0 0, .cycle
      66, .cancel 0 0, .cycle 64, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .cancel 0 0, .cycle 1, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0,
      .cycle 66, .cancel 0 0, .cycle 1, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 67,
      .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .cancel 0 0, .cycle 64, .exposeCycle 1, .cycle
      63, .exposeCycle 1, .cycle 63, .exposeCycle 1, .cycle 63, .exposeCycle 1, .cycle 63,
      .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 67, .braid 0 0 0,
      .cycle 68, .cancel 0 0, .cycle 66, .cancel 0 0, .cycle 1, .insert 4 .positive, .cycle 1, .insert
      3 .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .insert
      2 .positive, .cycle 1, .insert 3 .positive, .cycle 69, .braid 0 0 0, .cycle 70, .cancel 0 0,
      .cycle 68, .cancel 0 0, .cycle 3, .exposeCycle 1, .cycle 65, .exposeCycle 1, .insert 3
      .positive, .cycle 1, .insert 4 .positive, .cycle 69, .braid 0 0 0, .cycle 70, .cancel 0 0,
      .cycle 21, .exposeCycle 1, .cycle 67, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 71, .braid 0 0 0, .cycle 72, .cancel 0 0, .cycle 70, .exposeCycle 1, .cycle
      69, .exposeCycle 1, .cycle 69, .exposeCycle 1, .cycle 69, .exposeCycle 1, .insert 1 .positive,
      .cycle 1, .insert 0 .positive, .cycle 73, .braid 0 0 0, .cycle 74, .cancel 0 0, .cycle 72,
      .exposeCycle 1, .cycle 71, .cancel 0 0, .cycle 2, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 73, .braid 0 0 0, .cycle 74, .cancel 0 0, .cycle 72, .cancel 0 0, .cycle 70,
      .cancel 0 0, .cycle 7, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 71, .braid 0 0 0, .cycle 72, .cancel 0 0, .cycle 70, .exposeCycle 1, .cycle 69,
      .exposeCycle 1, .cycle 69, .cancel 0 0, .cycle 1, .exposeCycle 1, .insert 3 .positive, .cycle 1,
      .insert 2 .positive, .cycle 71, .braid 0 0 0, .cycle 72, .cancel 0 0, .cycle 70, .exposeCycle 1,
      .cycle 69, .cancel 0 0, .exposeCycle 1, .cycle 67, .exposeCycle 1, .cycle 67, .cancel 0 0,
      .cycle 13, .exposeCycle 1, .cycle 65, .exposeCycle 1, .cycle 65, .cancel 0 0, .cycle 4, .insert
      4 .positive, .cycle 1, .insert 3 .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0,
      .cycle 66, .exposeCycle 1, .cycle 65, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 69, .braid 0 0 0, .cycle 70, .cancel 0 0, .cycle 68, .exposeCycle 1, .cycle
      67, .exposeCycle 1, .cycle 67, .cancel 0 0, .cycle 3, .insert 1 .positive, .cycle 1, .insert 2
      .positive, .cycle 69, .braid 0 0 0, .cycle 70, .cancel 0 0, .cycle 68, .exposeCycle 1, .cycle
      67, .cancel 0 0, .cycle 2, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 69, .braid
      0 0 0, .cycle 70, .cancel 0 0, .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .cycle 65,
      .exposeCycle 1, .cycle 65, .exposeCycle 1, .cycle 65, .cancel 0 0, .cycle 10, .exposeCycle 1,
      .cycle 63, .exposeCycle 1, .cycle 63, .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 4
      .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .cycle
      65, .exposeCycle 1, .cycle 65, .exposeCycle 1, .cycle 65, .exposeCycle 1, .cycle 65, .cancel 0
      0, .cycle 3, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 67,
      .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .cycle 65, .exposeCycle 1,
      .cycle 65, .cancel 0 0, .cycle 1, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 2
      .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .cancel 0 0, .cycle 64,
      .cancel 0 0, .cycle 15, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 65, .braid 0
      0 0, .cycle 66, .cancel 0 0, .cycle 64, .exposeCycle 1, .cycle 63, .exposeCycle 1, .cycle 63,
      .cancel 0 0, .cycle 1, .exposeCycle 1, .cycle 61, .exposeCycle 1, .cycle 61, .cancel 0 0, .cycle
      6, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 63, .braid 0 0 0, .cycle 64,
      .cancel 0 0, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 65, .braid 0 0
      0, .cycle 66, .cancel 0 0, .cycle 64, .exposeCycle 1, .cycle 63, .exposeCycle 1, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0,
      .cycle 66, .cancel 0 0, .cycle 64, .cancel 0 0, .cycle 5, .insert 0 .positive, .cycle 1, .insert
      1 .positive, .cycle 65, .braid 0 0 0, .cycle 66, .cancel 0 0, .cycle 64, .exposeCycle 1, .cycle
      63, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 67, .braid 0 0 0,
      .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .cycle 65, .cancel 0 0, .exposeCycle 1,
      .cycle 63, .cancel 0 0, .cycle 4, .exposeCycle 1, .cycle 61, .exposeCycle 1, .cycle 61,
      .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 65, .braid 0 0 0,
      .cycle 66, .cancel 0 0, .cycle 64, .exposeCycle 1, .cycle 63, .exposeCycle 1, .cycle 63, .cancel
      0 0, .cycle 1, .exposeCycle 1, .cycle 61, .exposeCycle 1, .cycle 61, .cancel 0 0, .cycle 10,
      .cancel 0 0, .cycle 4, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 61, .braid 0 0
      0, .cycle 62, .cancel 0 0, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle
      63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62, .exposeCycle 1, .cycle 61, .exposeCycle 1,
      .cycle 61, .cancel 0 0, .cycle 3, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 63,
      .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1
      .positive, .cycle 65, .braid 0 0 0, .cycle 66, .cancel 0 0, .cycle 64, .cancel 0 0, .cycle 62,
      .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 65, .braid 0 0 0,
      .cycle 66, .cancel 0 0, .cycle 64, .cancel 0 0, .cycle 62, .exposeCycle 1, .cycle 61,
      .exposeCycle 1, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 65, .braid 0 0 0,
      .cycle 66, .cancel 0 0, .cycle 64, .cancel 0 0, .cycle 62, .exposeCycle 1, .cycle 61, .cancel 0
      0, .cycle 9, .cancel 0 0, .cycle 3, .cancel 0 0, .cycle 3, .insert 1 .positive, .cycle 1,
      .insert 0 .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0,
      .cycle 1, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 59, .braid 0 0 0, .cycle
      60, .cancel 0 0, .cycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 61, .braid
      0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .cancel 0 0, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 2 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .exposeCycle 1,
      .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel
      0 0, .cycle 62, .cancel 0 0, .cycle 60, .exposeCycle 1, .cycle 59, .exposeCycle 1, .insert 4
      .positive, .cycle 1, .insert 3 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0,
      .cycle 62, .cancel 0 0, .cycle 60, .exposeCycle 1, .cycle 59, .cancel 0 0, .cycle 7,
      .exposeCycle 1, .cycle 57, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle
      1, .cycle 57, .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 61,
      .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 11,
      .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 59, .braid 0 0 0,
      .cycle 60, .cancel 0 0, .cycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 61,
      .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .exposeCycle 1, .cycle 59, .exposeCycle 1,
      .cycle 59, .exposeCycle 1, .cycle 59, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62, .cancel 0 0, .cycle 60,
      .exposeCycle 1, .cycle 59, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62, .cancel 0 0, .cycle 60, .cancel 0 0,
      .cycle 11, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 61, .braid 0 0 0, .cycle
      62, .cancel 0 0, .cycle 60, .exposeCycle 1, .cycle 59, .exposeCycle 1, .insert 2 .positive,
      .cycle 1, .insert 1 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62,
      .cancel 0 0, .cycle 60, .exposeCycle 1, .cycle 59, .exposeCycle 1, .insert 3 .positive, .cycle
      1, .insert 2 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62, .cancel 0 0,
      .cycle 60, .exposeCycle 1, .cycle 59, .cancel 0 0, .cycle 8, .exposeCycle 1, .insert 3
      .positive, .cycle 1, .insert 2 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0,
      .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle 1, .cycle 57, .exposeCycle 1, .insert 4
      .positive, .cycle 1, .insert 3 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0,
      .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 57, .cancel
      0 0, .cycle 12, .cancel 0 0, .cycle 6, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 53,
      .exposeCycle 1, .cycle 53, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive,
      .cycle 57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55,
      .exposeCycle 1, .cycle 55, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive,
      .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle 1, .insert 4 .positive,
      .cycle 1, .insert 3 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60,
      .cancel 0 0, .cycle 58, .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 57, .exposeCycle 1,
      .cycle 57, .cancel 0 0, .cycle 7, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 59,
      .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle 1, .insert 3 .positive, .cycle 1,
      .insert 2 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .cancel 0 0,
      .cycle 58, .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 57, .cancel 0 0, .cycle 4,
      .exposeCycle 1, .cycle 55, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
      .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle
      1, .cycle 55, .cancel 0 0, .cycle 13, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle
      57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55, .exposeCycle 1,
      .cycle 55, .cancel 0 0, .cycle 3, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 57,
      .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 1, .insert 0 .positive, .cycle 1, .insert 1
      .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle 1, .cycle
      57, .cancel 0 0, .exposeCycle 1, .cycle 55, .exposeCycle 1, .cycle 55, .exposeCycle 1, .cycle
      55, .exposeCycle 1, .cycle 55, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0
      .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 56,
      .cancel 0 0, .cycle 8, .cancel 0 0, .cycle 44, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle
      51, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 51,
      .exposeCycle 1, .cycle 51, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .braid
      0 0 0, .cycle 2, .cancel 0 0, .cycle 50, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 53,
      .exposeCycle 1, .cycle 53, .insert 0 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .braid
      0 0 0, .cycle 2, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 54, .cancel 0 0, .cycle 4, .insert
      1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0,
      .cycle 50, .exposeCycle 1, .cycle 53, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle
      1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 54, .exposeCycle 1,
      .cycle 53, .cancel 0 0, .cycle 3, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1,
      .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 50, .cancel 0 0, .cycle 52, .exposeCycle 1, .cycle
      51, .exposeCycle 1, .cycle 51, .cancel 0 0, .cycle 13, .exposeCycle 1, .cycle 49, .exposeCycle
      1, .cycle 49, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .braid 0 0 0, .cycle
      2, .cancel 0 0, .cycle 48, .insert 1 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .braid
      0 0 0, .cycle 2, .cancel 0 0, .cycle 50, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 53,
      .cancel 0 0, .cycle 1, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .braid 0 0
      0, .cycle 2, .cancel 0 0, .cycle 50, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 53,
      .cancel 0 0, .cycle 1, .insert 3 .negative, .cycle 1, .insert 4 .negative, .cycle 1, .braid 0 0
      0, .cycle 2, .cancel 0 0, .cycle 50, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 53,
      .cancel 0 0, .cycle 1, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 51, .exposeCycle 1,
      .cycle 51, .exposeCycle 1, .cycle 51, .exposeCycle 1, .cycle 51, .cancel 0 0, .cycle 10, .cancel
      0 0, .cycle 3, .insert 2 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .cycle 46, .exposeCycle 1, .cycle 49, .cancel 0 0, .insert 3 .negative,
      .cycle 1, .insert 4 .negative, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 46,
      .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 49, .cancel 0 0, .cycle 1, .exposeCycle 1,
      .cycle 47, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 47, .cancel 0 0, .cycle 6, .cancel
      0 0, .cycle 44, .exposeCycle 1, .cycle 43, .cancel 0 0, .cancel 0 0, .cycle 40, .cancel 0 0,
      .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 1, .cancel 0 0, .cycle 30, .exposeCycle 1, .cycle
      29, .cancel 0 0, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .cycle 22, .cancel
      0 0, .cycle 20, .cancel 0 0, .cycle 18, .cancel 0 0, .cycle 16, .exposeCycle 1, .cycle 15,
      .cancel 0 0, .cancel 0 0, .cycle 11], .flype 0 2 3 true, .fixed 5 [.cycle 11, .braid 0 1 1,
      .exposeCycle 3], .flype 2 3 11 true, .fixed 5 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem reversed33232_4_checked : checkDetectionReplayTable reversed33232_4 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
