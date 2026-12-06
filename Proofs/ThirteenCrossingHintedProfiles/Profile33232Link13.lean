import Proofs.ThirteenCrossingHintedProfiles.Profile33232Pending

namespace Jones.ThirteenCrossing.HintedProfiles

private def linkEdits : List (BraidReduction.Edit 5) :=
  [.cycle 4, .insert 2 .negative, .cycle 1, .insert 1 .negative, .cycle 1, .insert 3 .positive,
    .cycle 1, .insert 4 .negative, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive,
    .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .positive, .cycle 1, .insert 0 .positive,
    .cycle 1, .insert 1 .negative, .cycle 1, .insert 0 .positive, .cycle 1, .insert 4 .negative,
    .cycle 1, .insert 3 .positive, .cycle 3, .insert 3 .positive, .cycle 1, .insert 4 .positive,
    .cycle 41, .braid 0 0 0, .cycle 42, .cancel 0 0, .cycle 6, .insert 0 .positive, .cycle 1,
    .insert 1 .positive, .cycle 43, .braid 0 0 0, .cycle 44, .cancel 0 0, .cycle 42, .exposeCycle
    1, .cycle 41, .exposeCycle 1, .cycle 1, .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 7,
    .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 45, .braid 0 0 0, .cycle 46, .cancel
    0 0, .cycle 1, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 47, .braid 0 0 0,
    .cycle 48, .cancel 0 0, .cycle 1, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle
    49, .braid 0 0 0, .cycle 50, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 46, .exposeCycle 1,
    .cycle 45, .exposeCycle 1, .cycle 3, .cancel 0 0, .cycle 1, .cancel 0 0, .cycle 5, .insert 3
    .positive, .cycle 1, .insert 4 .positive, .cycle 45, .braid 0 0 0, .cycle 46, .cancel 0 0,
    .cycle 44, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 43, .exposeCycle 1, .cycle 43,
    .exposeCycle 1, .cycle 43, .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive,
    .cycle 47, .braid 0 0 0, .cycle 48, .cancel 0 0, .cycle 46, .cancel 0 0, .cycle 9, .insert 2
    .positive, .cycle 1, .insert 3 .positive, .cycle 47, .braid 0 0 0, .cycle 48, .cancel 0 0,
    .cycle 46, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 45,
    .exposeCycle 1, .cycle 45, .cancel 0 0, .cycle 3, .exposeCycle 1, .insert 1 .positive, .cycle
    1, .insert 2 .positive, .cycle 47, .braid 0 0 0, .cycle 48, .cancel 0 0, .cycle 1, .insert 1
    .positive, .cycle 1, .insert 2 .positive, .cycle 49, .braid 0 0 0, .cycle 50, .cancel 0 0,
    .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 51, .braid 0 0 0, .cycle
    52, .cancel 0 0, .cycle 50, .exposeCycle 1, .exposeCycle 1, .cycle 2, .cancel 0 0, .cycle 1,
    .cancel 0 0, .cycle 7, .exposeCycle 1, .cycle 45, .exposeCycle 1, .cycle 45, .exposeCycle 1,
    .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 49, .braid 0 0 0, .cycle 50, .cancel
    0 0, .cycle 48, .exposeCycle 1, .insert 0 .positive, .cycle 1, .insert 1 .positive, .cycle 51,
    .braid 0 0 0, .cycle 52, .cancel 0 0, .cycle 50, .cancel 0 0, .cycle 48, .exposeCycle 1, .cycle
    47, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 47, .exposeCycle 1, .cycle 8, .insert 3
    .positive, .cycle 1, .insert 2 .positive, .cycle 51, .braid 0 0 0, .cycle 52, .cancel 0 0,
    .cycle 50, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 53,
    .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 1, .insert 2 .positive,
    .cycle 1, .insert 1 .positive, .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 1,
    .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 55, .braid 0 0 0, .cycle 56, .cancel
    0 0, .cycle 54, .exposeCycle 1, .exposeCycle 1, .cycle 2, .cancel 0 0, .cycle 4, .exposeCycle
    1, .cycle 51, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 55,
    .braid 0 0 0, .cycle 56, .cancel 0 0, .cycle 1, .insert 2 .positive, .cycle 1, .insert 3
    .positive, .cycle 57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle
    55, .exposeCycle 1, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 59, .braid 0 0
    0, .cycle 60, .cancel 0 0, .cycle 7, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle
    61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 1, .insert 1 .positive, .cycle 1, .insert 2
    .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62, .exposeCycle 1, .insert
    3 .positive, .cycle 1, .insert 2 .positive, .cycle 65, .braid 0 0 0, .cycle 66, .cancel 0 0,
    .cycle 4, .exposeCycle 1, .cycle 63, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1
    .positive, .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 7, .cancel 0 0, .cycle 3,
    .cancel 0 0, .cycle 12, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 65, .braid 0
    0 0, .cycle 66, .cancel 0 0, .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive,
    .cycle 67, .braid 0 0 0, .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .cycle 65, .cancel
    0 0, .cycle 2, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 67, .braid 0 0 0,
    .cycle 68, .cancel 0 0, .cycle 66, .exposeCycle 1, .cycle 65, .cancel 0 0, .exposeCycle 1,
    .cycle 63, .exposeCycle 1, .cycle 63, .exposeCycle 1, .cycle 63, .exposeCycle 1, .cycle 63,
    .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 67, .braid 0 0 0,
    .cycle 68, .cancel 0 0, .cycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle
    69, .braid 0 0 0, .cycle 70, .cancel 0 0, .cycle 68, .exposeCycle 1, .cycle 67, .exposeCycle 1,
    .cycle 67, .exposeCycle 1, .cycle 67, .cancel 0 0, .cycle 2, .exposeCycle 1, .insert 2
    .positive, .cycle 1, .insert 3 .positive, .cycle 69, .braid 0 0 0, .cycle 70, .cancel 0 0,
    .cycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 71, .braid 0 0 0, .cycle
    72, .cancel 0 0, .cycle 70, .cancel 0 0, .cycle 68, .cancel 0 0, .cycle 1, .cancel 0 0, .cycle
    4, .cancel 0 0, .cycle 10, .cancel 0 0, .cycle 3, .exposeCycle 1, .insert 2 .positive, .cycle
    1, .insert 3 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62, .cancel 0
    0, .cycle 60, .cancel 0 0, .cycle 5, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle
    61, .braid 0 0 0, .cycle 62, .cancel 0 0, .cycle 60, .exposeCycle 1, .insert 2 .positive,
    .cycle 1, .insert 3 .positive, .cycle 63, .braid 0 0 0, .cycle 64, .cancel 0 0, .cycle 62,
    .cancel 0 0, .cycle 60, .cancel 0 0, .cycle 2, .exposeCycle 1, .cycle 57, .exposeCycle 1,
    .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 61, .braid 0 0 0, .cycle 62, .cancel
    0 0, .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 5, .exposeCycle 1, .insert 3
    .positive, .cycle 1, .insert 2 .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0,
    .cycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 61, .braid 0 0 0, .cycle
    62, .cancel 0 0, .cycle 60, .cancel 0 0, .cycle 58, .exposeCycle 1, .cycle 57, .exposeCycle 1,
    .cycle 57, .cancel 0 0, .cycle 3, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3
    .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 56,
    .exposeCycle 1, .cycle 55, .cancel 0 0, .cycle 10, .insert 4 .positive, .cycle 1, .insert 3
    .positive, .cycle 57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .insert
    4 .positive, .cycle 1, .insert 3 .positive, .cycle 59, .braid 0 0 0, .cycle 60, .cancel 0 0,
    .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55, .exposeCycle 1, .cycle 55,
    .exposeCycle 1, .insert 3 .positive, .cycle 1, .insert 4 .positive, .cycle 59, .braid 0 0 0,
    .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55,
    .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 3 .positive, .cycle 59, .braid 0 0 0,
    .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55,
    .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive, .cycle 59, .braid 0 0 0,
    .cycle 60, .cancel 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55,
    .exposeCycle 1, .cycle 55, .cancel 0 0, .cycle 17, .exposeCycle 1, .cycle 53, .cancel 0 0,
    .cycle 2, .exposeCycle 1, .cycle 51, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0
    .positive, .cycle 55, .braid 0 0 0, .cycle 56, .cancel 0 0, .cycle 54, .exposeCycle 1, .cycle
    53, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 57, .braid 0 0
    0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle 55, .exposeCycle 1, .cycle 55,
    .exposeCycle 1, .cycle 55, .cancel 0 0, .cycle 4, .insert 2 .positive, .cycle 1, .insert 1
    .positive, .cycle 57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle
    55, .exposeCycle 1, .cycle 55, .cancel 0 0, .cycle 3, .insert 3 .positive, .cycle 1, .insert 2
    .positive, .cycle 57, .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .exposeCycle 1, .cycle
    55, .cancel 0 0, .cycle 2, .insert 4 .positive, .cycle 1, .insert 3 .positive, .cycle 57,
    .braid 0 0 0, .cycle 58, .cancel 0 0, .cycle 56, .cancel 0 0, .cycle 54, .cancel 0 0, .cycle 9,
    .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 55, .braid 0 0 0,
    .cycle 56, .cancel 0 0, .cycle 54, .cancel 0 0, .cycle 52, .exposeCycle 1, .cycle 51, .cancel 0
    0, .cycle 7, .exposeCycle 1, .cycle 49, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert
    0 .positive, .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle
    50, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 53, .braid 0 0
    0, .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50, .exposeCycle 1, .insert 1
    .positive, .cycle 1, .insert 2 .positive, .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0,
    .cycle 1, .insert 3 .positive, .cycle 1, .insert 2 .positive, .cycle 55, .braid 0 0 0, .cycle
    56, .cancel 0 0, .cycle 54, .cancel 0 0, .cycle 1, .insert 4 .positive, .cycle 1, .insert 3
    .positive, .cycle 55, .braid 0 0 0, .cycle 56, .cancel 0 0, .cycle 54, .cancel 0 0, .cycle 52,
    .cancel 0 0, .cycle 3, .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive,
    .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .exposeCycle 1, .cycle 51,
    .exposeCycle 1, .cycle 51, .cancel 0 0, .cycle 1, .exposeCycle 1, .insert 3 .positive, .cycle
    1, .insert 2 .positive, .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .cancel 0
    0, .cycle 50, .cancel 0 0, .cycle 18, .insert 1 .positive, .cycle 1, .insert 0 .positive,
    .cycle 51, .braid 0 0 0, .cycle 52, .cancel 0 0, .cycle 50, .exposeCycle 1, .cycle 49,
    .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 0 .positive, .cycle 53, .braid 0 0 0,
    .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50, .exposeCycle 1, .insert 2 .positive,
    .cycle 1, .insert 1 .positive, .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52,
    .cancel 0 0, .cycle 50, .exposeCycle 1, .insert 1 .positive, .cycle 1, .insert 2 .positive,
    .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50,
    .exposeCycle 1, .insert 2 .positive, .cycle 1, .insert 1 .positive, .cycle 53, .braid 0 0 0,
    .cycle 54, .cancel 0 0, .cycle 52, .cancel 0 0, .cycle 50, .exposeCycle 1, .insert 3 .positive,
    .cycle 1, .insert 2 .positive, .cycle 53, .braid 0 0 0, .cycle 54, .cancel 0 0, .cycle 52,
    .cancel 0 0, .cycle 50, .cancel 0 0, .cycle 48, .cancel 0 0, .cycle 14, .exposeCycle 1, .cycle
    45, .exposeCycle 1, .cycle 45, .cancel 0 0, .cycle 32, .exposeCycle 1, .cycle 43, .cancel 0 0,
    .exposeCycle 1, .cycle 41, .exposeCycle 1, .cycle 41, .cancel 0 0, .cycle 1, .cancel 0 0,
    .cycle 38, .cancel 0 0, .cycle 36, .cancel 0 0, .cycle 34, .cancel 0 0, .cycle 32, .cancel 0 0,
    .cycle 30, .cancel 0 0, .cycle 28, .cancel 0 0, .cycle 26, .cancel 0 0, .cycle 24, .cancel 0 0,
    .cycle 22, .cancel 0 0, .cycle 20, .exposeCycle 1, .cycle 19, .exposeCycle 1, .cycle 19,
    .cancel 0 0, .cycle 1, .exposeCycle 1, .cycle 17, .exposeCycle 1, .cycle 17, .cancel 0 0,
    .cycle 1, .cancel 0 0, .cycle 14, .cancel 0 0, .cycle 7]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem linkChecked :
    BraidReduction.check pending33232[13]! pending33232[10]! linkEdits = true := by
  decide +kernel

theorem pending33232Link13 :
    MarkovEquivalent ⟨5, pending33232[13]!⟩ ⟨5, pending33232[10]!⟩ :=
  BraidReduction.check_sound linkChecked

end Jones.ThirteenCrossing.HintedProfiles
