import Proofs.ThirteenCrossingProfileReplays

namespace Jones.ThirteenCrossing.HintedProfiles

private def p (i : Fin 5) : Crossing 5 := ⟨i,.positive⟩
private def m (i : Fin 5) : Crossing 5 := ⟨i,.negative⟩

def replay33223_4 : ShorteningTable 5 :=
  [([p 0, p 0, p 1, m 0, m 3, m 2, m 1, m 1, p 4, m 3, p 2, p 4, p 4],
    [.fixed 5 [.cycle 3, .insert 0 .negative, .cycle 13, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle
      2, .insert 3 .negative, .cycle 13, .braid 0 0 0, .cycle 4, .insert 3 .negative, .cycle 1,
      .exposeCycle 1, .cycle 14, .cancel 0 0, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 4, .insert 3 .negative, .cycle 1, .exposeCycle 1, .cycle 18, .cancel 0 0,
      .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 1, .braid 0 0 0, .cycle 3,
      .insert 2 .positive, .cycle 1, .exposeCycle 1, .cycle 22, .cancel 0 0, .cycle 22, .insert 4
      .positive, .cycle 1, .insert 2 .negative, .cycle 4, .exposeCycle 1, .cycle 23, .exposeCycle 1,
      .braid 0 0 0, .cycle 24, .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle 8, .insert 3 .positive,
      .cycle 1, .insert 4 .positive, .cycle 22, .braid 0 0 0, .cycle 28, .exposeCycle 1, .cycle 2,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 25, .braid 0 0 0, .cycle
      26, .cancel 0 0, .cycle 1, .insert 2 .negative, .cycle 2, .exposeCycle 1, .cycle 25, .cancel 0
      0, .cycle 22, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 3, .exposeCycle 1, .cycle 1, .braid 0
      0 0, .cycle 3, .insert 0 .positive, .cycle 1, .exposeCycle 1, .cycle 22, .cancel 0 0, .cycle 1,
      .insert 1 .negative, .cycle 23, .braid 0 0 0, .cycle 3, .insert 0 .negative, .cycle 1, .braid 0
      0 0, .cycle 25, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle
      1, .cycle 25, .exposeCycle 1, .cycle 25, .exposeCycle 1, .cycle 3, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 19, .insert 0 .positive, .cycle 1,
      .insert 1 .positive, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 27,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 3, .braid 0 0 0, .cycle 30, .exposeCycle
      1, .cycle 2, .exposeCycle 1, .cycle 28, .braid 0 0 0, .cycle 1, .insert 4 .negative, .cycle 1,
      .exposeCycle 1, .cycle 28, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle
      1, .insert 3 .negative, .cycle 27, .braid 0 0 0, .cycle 1, .insert 4 .positive, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 7, .exposeCycle 1, .cycle 33,
      .exposeCycle 1, .cycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 28, .exposeCycle 1, .cycle 33,
      .cancel 0 0, .cycle 32, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle 1,
      .braid 0 0 0, .cycle 32, .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 38, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 39, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .exposeCycle 1, .cycle 37, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 37, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .exposeCycle 1, .cycle 37, .cancel 0 0, .insert 4 .negative, .cycle 1, .insert 3 .negative,
      .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative,
      .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 47, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 46, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .exposeCycle 1, .cycle 49, .exposeCycle 1, .cycle 49, .exposeCycle 1,
      .cycle 45, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 42, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle
      1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 45, .cancel 0 0, .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert
      2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 4, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .cycle 55, .exposeCycle 1, .braid 0 0 0, .cycle 3, .exposeCycle 1,
      .cycle 57, .exposeCycle 1, .cycle 54, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 57, .exposeCycle 1, .cycle 53, .exposeCycle 1,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 50, .cancel 0 0, .cycle 56, .cancel 0 0,
      .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 45, .exposeCycle 1, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 45, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0
      0, .cycle 47, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 45, .cancel 0 0,
      .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 44, .cancel 0 0, .cycle 42, .cancel 0 0,
      .insert 4 .negative, .cycle 1, .insert 3 .negative, .cycle 1, .insert 2 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 46, .exposeCycle 1, .exposeCycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 45, .cancel 0 0, .cycle 48, .cancel 0 0, .insert
      3 .negative, .cycle 1, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0
      .negative, .cycle 3, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 51, .exposeCycle 1, .braid 0
      0 0, .cycle 3, .exposeCycle 1, .cycle 53, .exposeCycle 1, .cycle 50, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 47, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50, .cancel
      0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .insert 0 .negative, .cycle 42, .cancel 0
      0, .cycle 44, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 2, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 40, .cancel 0
      0, .cycle 44, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 2, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 43, .exposeCycle 1, .braid 0 0 0, .cycle 40,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 41, .exposeCycle 1, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 41, .cancel 0 0, .cycle 44, .cancel 0 0,
      .cycle 42, .cancel 0 0, .cycle 40, .cancel 0 0, .cycle 38, .cancel 0 0, .insert 0 .negative,
      .cycle 34, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 35, .braid 0 0
      0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0
      0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .exposeCycle 1, .cycle 33, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .exposeCycle 1, .cycle 33, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle
      32, .cancel 0 0, .cycle 30, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 28, .exposeCycle 1,
      .cycle 2, .exposeCycle 1, .cycle 26, .braid 0 0 0, .cycle 2, .insert 2 .negative, .cycle 30,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 4], .trim 30 false,
      .fixed 4 [.cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .insert 0
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 28, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 27, .exposeCycle 1, .cycle 30,
      .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1,
      .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 22,
      .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 25,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 28, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0 0, .insert 2 .positive, .cycle 1,
      .insert 3 .positive, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 26, .exposeCycle
      1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 27, .cancel 0 0, .cycle 25, .cancel 0 0, .insert
      2 .positive, .cycle 1, .insert 3 .positive, .cycle 24, .exposeCycle 1, .exposeCycle 1, .braid 0
      0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle
      1, .exposeCycle 1, .braid 0 0 0, .cycle 26, .insert 1 .positive, .cycle 1, .insert 2 .positive,
      .cycle 1, .insert 3 .positive, .cycle 30, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle
      1, .cycle 29, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 27, .cancel 0
      0, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1,
      .insert 3 .positive, .cycle 30, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle
      29, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 29, .exposeCycle 1, .cycle 32, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 30, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .cycle 23, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 23, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 23,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 23, .exposeCycle 1, .cycle 26, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 17, .cancel 0 0, .insert 0
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 24, .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .cycle 21,
      .cancel 0 0, .cycle 14, .braid 0 0 0, .cycle 3, .insert 1 .positive, .cycle 1, .exposeCycle 1,
      .cycle 19, .cancel 0 0, .cycle 19, .insert 3 .positive, .cycle 1, .insert 1 .negative, .cycle 4,
      .exposeCycle 1, .cycle 20, .exposeCycle 1, .braid 0 0 0, .cycle 21, .exposeCycle 1, .cycle 22,
      .cancel 0 0, .cycle 4, .braid 0 0 0, .cycle 21, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle
      18, .braid 0 0 0, .cycle 3, .insert 1 .positive, .cycle 1, .exposeCycle 1, .cycle 21, .cancel 0
      0, .cycle 21, .insert 3 .positive, .cycle 1, .insert 1 .negative, .cycle 4, .exposeCycle 1,
      .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .cycle 24, .cancel 0 0,
      .cycle 4, .braid 0 0 0, .cycle 23, .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 22,
      .exposeCycle 1, .cycle 22, .exposeCycle 1, .cycle 22, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .insert 0 .positive, .cycle 1, .exposeCycle 1, .cycle 23, .cancel 0 0, .cycle 1, .insert 1
      .negative, .cycle 24, .braid 0 0 0, .cycle 3, .insert 0 .negative, .cycle 1, .braid 0 0 0,
      .cycle 26, .exposeCycle 1, .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 27, .insert 0
      .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
      .positive, .cycle 32, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 29, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 4, .cancel 0 0, .cycle 33,
      .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 29, .cancel 0 0, .insert 3 .positive, .cycle 27,
      .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 32,
      .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .cycle 31,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .exposeCycle
      1, .braid 0 0 0, .cycle 33, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 33,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 31, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 31, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 31, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 34, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 35,
      .cancel 0 0, .insert 3 .positive, .cycle 32, .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31,
      .cancel 0 0, .cycle 29, .cancel 0 0, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle
      1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 32, .exposeCycle 1, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 31, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 31, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 29, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 31, .exposeCycle 1, .cycle 34, .exposeCycle 1, .cycle 1,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 32, .exposeCycle 1, .braid 0 0 0, .cycle 4,
      .cancel 0 0, .cycle 33, .cancel 0 0, .cycle 31, .cancel 0 0, .cycle 22, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 27,
      .cancel 0 0, .cycle 25, .cancel 0 0, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle
      21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 24, .exposeCycle 1, .braid 0 0 0, .cycle 3,
      .cancel 0 0, .cycle 25, .cancel 0 0, .cycle 23, .cancel 0 0, .insert 2 .positive, .cycle 1,
      .insert 3 .positive, .cycle 22, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23,
      .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 21, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .exposeCycle 1, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1,
      .exposeCycle 1, .braid 0 0 0, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 21, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 23, .cancel 0 0, .cycle 23,
      .cancel 0 0, .cycle 21, .cancel 0 0, .cycle 19, .cancel 0 0, .cycle 6], .trim 17 true, .fixed 3
      [.cycle 16, .cancel 0 0, .cycle 14, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 1
      .negative, .cycle 1, .insert 0 .negative, .cycle 16, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 15, .exposeCycle 1, .braid 0 0 0, .cycle 17, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 15, .exposeCycle 1, .braid 0 0 0, .cycle 17, .exposeCycle 1, .braid 0 0 0, .cycle 17,
      .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 15, .cancel 0 0, .insert 2 .negative, .cycle 1,
      .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 2, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 18, .cancel 0 0, .insert 0
      .negative, .cycle 1, .braid 0 0 0, .cycle 19, .cancel 0 0, .insert 0 .negative, .cycle 1, .braid
      0 0 0, .cycle 19, .cancel 0 0, .cycle 20, .cancel 0 0, .cycle 18, .cancel 0 0, .insert 2
      .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 20, .cancel 0 0,
      .cycle 20, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 1, .braid 0 0
      0, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 20, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 2, .braid
      0 0 0, .cycle 2, .exposeCycle 1, .cycle 23, .exposeCycle 1, .braid 0 0 0, .cycle 22, .cancel 0
      0, .cycle 24, .cancel 0 0, .cycle 22, .cancel 0 0, .insert 0 .negative, .cycle 20, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 19, .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0,
      .cycle 2, .exposeCycle 1, .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19,
      .exposeCycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 19,
      .cancel 0 0, .cycle 20, .cancel 0 0, .cycle 18, .cancel 0 0, .cycle 6, .insert 2 .negative,
      .cycle 1, .exposeCycle 1, .cancel 0 0, .cycle 16, .braid 0 0 0, .cycle 3, .insert 2 .positive,
      .cycle 15, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative,
      .cycle 22, .cancel 0 0, .insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 21, .cancel 0 0,
      .insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 21, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 23, .braid 0 0 0, .cycle 2, .exposeCycle 1,
      .cycle 21, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 0
      .negative, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0
      0 0, .cycle 24, .cancel 0 0, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1,
      .insert 0 .negative, .cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 29, .exposeCycle
      1, .braid 0 0 0, .cycle 28, .cancel 0 0, .cycle 30, .cancel 0 0, .insert 1 .negative, .cycle 1,
      .insert 0 .negative, .cycle 1, .braid 0 0 0, .cycle 29, .cancel 0 0, .cycle 30, .cancel 0 0,
      .cycle 25, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .insert 2 .negative,
      .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 26, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 2,
      .exposeCycle 1, .cycle 25, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1,
      .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .cancel 0 0, .cycle
      26, .cancel 0 0, .insert 1 .negative, .cycle 1, .insert 0 .negative, .cycle 1, .braid 0 0 0,
      .cycle 25, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .insert 0 .negative,
      .cycle 22, .cancel 0 0, .cycle 22, .cancel 0 0, .cycle 20, .cancel 0 0, .insert 0 .negative,
      .cycle 18, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0,
      .cycle 19, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 17, .exposeCycle 1, .braid 0 0 0,
      .cycle 19, .cancel 0 0, .cycle 18, .cancel 0 0, .cycle 16, .cancel 0 0, .cycle 9, .braid 0 0 0,
      .cycle 3, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 10, .cancel 0 0, .cycle 12], .flype 0 2 5
      false, .fixed 3 [.cycle 5, .insert 1 .negative, .cycle 9, .braid 0 0 0, .cycle 4, .braid 0 0 0,
      .cycle 3, .braid 0 0 0, .cycle 8, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 1,
      .insert 2 .positive, .cycle 16, .braid 0 0 0, .cycle 2, .cancel 0 0, .insert 2 .positive, .cycle
      19, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 23, .insert 1 .positive, .cycle
      1, .insert 2 .positive, .cycle 26, .exposeCycle 1, .braid 0 0 0, .cycle 27, .braid 0 0 0, .cycle
      2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0, .cycle 27, .exposeCycle 1, .braid 0
      0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0,
      .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0,
      .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0,
      .cycle 27, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0, .insert 0 .positive,
      .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 26, .exposeCycle 1, .braid
      0 0 0, .cycle 27, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0
      0, .cycle 24, .braid 0 0 0, .cycle 2, .exposeCycle 1, .cycle 25, .exposeCycle 1, .braid 0 0 0,
      .cycle 3, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 18, .braid 0 0 0, .cycle 2, .exposeCycle
      1, .cycle 21, .exposeCycle 1, .braid 0 0 0, .cycle 3, .cancel 0 0, .cycle 22, .cancel 0 0,
      .cycle 15, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 18, .cancel 0 0, .insert 1 .positive,
      .cycle 1, .insert 2 .positive, .cycle 16, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 18,
      .cancel 0 0, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 18, .cancel 0 0, .insert
      0 .positive, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 20, .braid 0 0
      0, .cycle 2, .cancel 0 0, .insert 2 .positive, .cycle 22, .cancel 0 0, .cycle 22, .cancel 0 0,
      .cycle 20, .cancel 0 0, .cycle 2, .cancel 0 0, .cycle 16, .cancel 0 0, .cycle 1, .insert 2
      .positive, .cycle 16, .exposeCycle 1, .cycle 15, .cancel 0 0, .cycle 3, .cancel 0 0, .cycle 12,
      .cancel 0 0, .cycle 10, .cancel 0 0]])]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem replay33223_4_checked : checkDetectionReplayTable replay33223_4 = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
