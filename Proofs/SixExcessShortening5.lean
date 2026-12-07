import Proofs.SixExcessShortening

/-! Checked shortening recipes at six excess crossings on 5 strands. -/

namespace Jones.OverlapPartition.SixExcess5

open BoundaryMatchingTransfer BraidReduction AdjacentProjection

def exceptions : List (BraidWord 4) := [

]

private def recipes : Array (List (Edit 4)) := #[
  [.cycle 4, .exposeCycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
  [.cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
  [.cycle 4, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 4, .cycle 1, .braid 0 0 4],
  [.cycle 1, .braid 0 0 0, .cycle 8, .braid 1 1 1],
  [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 2],
  [.cycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 8, .exposeCycle 1, .braid 0 0 0],
  [.cycle 4, .exposeCycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
  [.cycle 5, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 2, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 1, .cycle 8, .exposeCycle 1, .braid 0 0 0],
  [.cycle 2, .braid 0 0 0, .cycle 2, .braid 0 1 1, .cycle 5, .braid 0 2 3, .cycle 7, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 7, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 6, .braid 0 0 0, .cycle 2, .cancel 0 1],
  [.cycle 3, .exposeCycle 1, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 4],
  [.cycle 7, .braid 0 0 0],
  [.cycle 3, .exposeCycle 1, .braid 0 0 4, .cycle 1, .braid 0 0 4],
  [.cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 4, .braid 0 0 0, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3],
  [.cycle 6, .braid 0 0 0],
  [.cycle 1, .braid 0 0 0, .cycle 9, .braid 0 0 0],
  [.cycle 4, .exposeCycle 1, .braid 1 1 2],
  [.cycle 4, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 2, .braid 0 0 1, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2],
  [.cycle 4, .braid 1 1 1],
  [.cycle 4, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 8, .braid 0 0 2, .cycle 9, .exposeCycle 1, .braid 0 0 5],
  [.cycle 6, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 2 4, .cycle 1, .braid 0 0 4],
  [.cycle 6, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 1, .braid 0 0 0, .cycle 7, .braid 2 2 2],
  [.cycle 3, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
  [.cycle 3, .braid 1 1 2, .cycle 1, .braid 0 0 2],
  [.braid 0 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 5, .braid 0 1 1, .cycle 4, .exposeCycle 1, .braid 0 0 3, .cycle 7, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 2],
  [.cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 7, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 4, .cycle 1, .braid 0 0 4],
  [.cycle 6, .braid 0 0 1],
  [.cycle 8, .braid 0 1 1, .cycle 4, .exposeCycle 1, .braid 0 0 3, .cycle 7, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 5, .braid 0 0 0],
  [.cycle 9, .braid 0 0 0, .cycle 3, .exposeCycle 1, .braid 0 0 4, .cycle 8, .exposeCycle 1, .braid 0 0 0],
  [.cycle 6, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 1 2, .cycle 1, .braid 0 0 2],
  [.cycle 5, .braid 0 0 1],
  [.cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 2],
  [.cycle 4, .braid 0 0 0, .cycle 4, .braid 0 0 4, .cycle 8, .exposeCycle 1, .braid 0 0 0],
  [.cycle 4, .braid 0 0 0],
  [.cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 5, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 4, .cycle 1, .braid 0 0 4],
  [.cycle 6, .exposeCycle 1, .braid 0 0 0, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 2, .exposeCycle 1, .braid 1 1 2],
  [.cycle 3, .braid 0 0 0, .cycle 4, .braid 0 0 4, .cycle 8, .exposeCycle 1, .braid 0 0 0],
  [.cycle 2, .braid 1 1 1],
  [.cycle 6, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 4, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 4],
  [.cycle 3, .braid 0 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2],
  [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 2, .braid 1 1 2],
  [.cycle 5, .exposeCycle 1, .braid 0 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 2],
  [.cycle 7, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 4],
  [.cycle 3, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 9, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 9, .exposeCycle 1, .braid 0 0 5],
  [.cycle 4, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 8, .braid 0 0 4, .cycle 9, .braid 0 0 0],
  [.cycle 3, .exposeCycle 1, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 4],
  [.cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
  [.cycle 5, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 4, .exposeCycle 1, .braid 0 0 0, .cycle 4, .exposeCycle 1, .exposeCycle 1, .braid 0 1 1, .cycle 2, .cancel 0 1],
  [.cycle 4, .exposeCycle 1, .braid 0 0 0, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3],
  [.cycle 2, .braid 1 1 2, .cycle 1, .braid 0 0 2],
  [.cycle 7, .braid 0 0 4, .cycle 9, .braid 0 0 0],
  [.cycle 5, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 3, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 9, .exposeCycle 1, .braid 0 0 1, .cycle 5, .braid 0 0 0, .cycle 3, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3, .cycle 7, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 5, .braid 0 0 0, .cycle 2, .cancel 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 8, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 4, .cycle 1, .braid 0 0 4],
  [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 9, .exposeCycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 7, .braid 0 0 1, .cycle 5, .exposeCycle 1, .exposeCycle 1, .braid 0 2 2],
  [.cycle 9, .exposeCycle 1, .braid 0 0 1, .cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3, .cycle 7, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
  [.cycle 7, .braid 0 0 0, .cycle 9, .braid 0 0 0],
  [.cycle 3, .braid 0 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
  [.cycle 9, .exposeCycle 1, .braid 0 0 1, .cycle 8, .exposeCycle 1, .exposeCycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
  [.cycle 7, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .braid 0 1 2, .cycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 2],
  [.cycle 4, .braid 0 0 1, .cycle 8, .braid 1 1 1],
  [.cycle 5, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0]
]

private def entries : List (List Nat × List (Option Nat)) := [
  ([0, 0, 0, 1, 0, 2, 1, 3, 2, 3], [some 0]),
  ([0, 0, 1, 0, 1, 2, 1, 3, 2, 3], [some 1, some 2, some 1, some 3]),
  ([0, 0, 1, 0, 2, 1, 3, 2, 1, 3], [some 4, some 5, some 4, some 5]),
  ([0, 0, 2, 1, 0, 3, 2, 1, 1, 3], [some 6]),
  ([0, 0, 1, 1, 0, 2, 1, 3, 2, 3], [some 7]),
  ([0, 0, 1, 2, 1, 0, 3, 2, 1, 3], [some 8, some 9, some 8, some 10]),
  ([0, 0, 2, 1, 3, 2, 1, 0, 1, 3], [some 11, some 12, some 11, some 13]),
  ([0, 0, 1, 0, 2, 1, 2, 3, 2, 3], [some 14, some 14, some 15, some 15, some 15, some 15, some 15, some 16, some 15, some 15, some 16, some 17, some 15, some 16, some 15, some 15, some 14, some 14, some 15, some 15, some 15, some 14, some 15, some 15, some 14, some 15, some 15, some 14]),
  ([0, 0, 1, 0, 2, 1, 3, 2, 3, 2], [some 15, some 15, some 18, some 19, some 19, some 19, some 19, some 19, some 19, some 19, some 19, some 19, some 19, some 19, some 19, some 20, some 15, some 15, some 20, some 15, some 20, some 15, some 15, some 19, some 19, some 19, some 19, some 19]),
  ([0, 0, 2, 1, 0, 2, 3, 2, 1, 3], [some 21, some 21, some 22, some 6, some 21, some 21, some 21, some 22, some 22, some 6, some 22, some 22, some 21, some 21, some 21, some 21, some 21, some 21, some 23, some 6, some 22, some 22, some 21, some 21, some 21, some 21, some 21, some 21]),
  ([0, 0, 2, 1, 0, 3, 2, 3, 2, 1], [some 24, some 24, some 24, some 24, some 24, some 25, some 6, some 25, some 24, some 24, some 24, some 25, some 25, some 26, some 24, some 24, some 24, some 24, some 24, some 24, some 24, some 6, some 25, some 27, some 25, some 25, some 24, some 24]),
  ([0, 0, 1, 0, 2, 1, 3, 2, 3, 3], [some 15, some 15, some 28, some 28, some 15, some 15, some 15, some 28, some 28, some 15, some 15, some 15, some 28, some 15, some 15, some 29, some 15, some 15, some 29, some 15, some 15, some 15, some 28, some 15, some 15, some 28]),
  ([0, 0, 1, 0, 3, 2, 1, 3, 3, 2], [some 30, some 31, some 31, some 31, some 30, some 31, some 31, some 31, some 31, some 20, some 30, some 31, some 31, some 31, some 30, some 31, some 31, some 31, some 30, some 20, some 31, some 31, some 31, some 30, some 30, some 31]),
  ([0, 1, 0, 1, 1, 2, 1, 3, 2, 3], [some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 1, 3], [some 33, some 32, some 32, some 32, some 34, some 32, some 32, some 32]),
  ([0, 1, 0, 2, 1, 3, 2, 1, 1, 3], [some 32, some 32, some 32, some 32]),
  ([0, 2, 1, 0, 3, 2, 1, 1, 1, 3], []),
  ([0, 1, 0, 1, 2, 1, 1, 3, 2, 3], [some 32, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 2, 1, 1, 3, 2, 1, 3], [some 32, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 1, 2, 1, 2, 3, 2, 3], [some 35, some 14, some 14, some 32, some 32, some 35, some 32, some 35, some 32, some 32, some 32, some 35, some 32, some 32, some 32, some 32, some 14, some 32, some 14, some 32, some 32, some 32, some 32, some 32, some 35, some 32]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 3, 2], [some 19, some 36, some 32, some 32, some 19, some 32, some 19, some 32, some 32, some 32, some 19, some 19, some 32, some 32, some 19, some 32, some 32, some 37, some 32, some 32, some 32, some 32, some 32, some 32, some 19, some 32]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 1, 3], [some 38, some 38, some 39, some 32, some 38, some 38, some 32, some 32, some 32, some 40, some 32, some 32, some 32, some 32, some 38, some 38, some 32, some 32, some 38, some 32, some 32, some 32, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 2, 1, 3, 2, 3, 2, 1], [some 41, some 41, some 32, some 41, some 41, some 42, some 32, some 32, some 32, some 41, some 32, some 41, some 43, some 32, some 32, some 32, some 32, some 32, some 41, some 32, some 32, some 32, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 1, 2, 3, 2, 1, 3, 2], [some 44, some 32, some 32, some 32, some 45, some 44, some 32, some 32, some 32, some 32, some 32, some 44, some 32, some 44, some 44, some 32, some 46, some 44, some 44, some 32, some 32, some 32, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 1, 3, 2, 3, 2, 1, 2], [some 47, some 32, some 47, some 32, some 32, some 32, some 32, some 47, some 32, some 32, some 48, some 32, some 32, some 47, some 49, some 47, some 32, some 47, some 32, some 32, some 32, some 47, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 2, 3, 2, 1, 3, 2, 1], [some 50, some 51, some 32, some 32, some 51, some 51, some 51, some 51, some 32, some 32, some 32, some 51, some 32, some 32, some 32, some 32, some 32, some 32, some 32, some 32, some 52, some 51, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 3, 2, 3, 2, 1, 2, 1], [some 53, some 32, some 53, some 54, some 32, some 53, some 53, some 32, some 53, some 32, some 32, some 32, some 53, some 32, some 32, some 32, some 32, some 32, some 32, some 54, some 32, some 53, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 2, 1, 2, 1, 3, 2, 3], [some 35, some 32, some 32, some 35, some 35, some 32, some 55, some 35, some 32, some 32, some 56, some 32, some 35, some 32, some 35, some 14, some 32, some 32]),
  ([0, 1, 0, 3, 2, 1, 3, 2, 1, 2], [some 57, some 58, some 32, some 32, some 32, some 59, some 32, some 32, some 32, some 57, some 58, some 58, some 32, some 58, some 57, some 60, some 32, some 32]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 3, 3], [some 28, some 61, some 32, some 32, some 62, some 28, some 28, some 32, some 32, some 37, some 32, some 28, some 32, some 37, some 32, some 32, some 32, some 63, some 32, some 32, some 37, some 32, some 32, some 32, some 32, some 32, some 37, some 32]),
  ([0, 1, 0, 1, 3, 2, 1, 3, 3, 2], [some 64, some 32, some 65, some 32, some 64, some 32, some 66, some 32, some 32, some 64, some 32, some 32, some 32, some 64, some 66, some 64, some 32, some 64, some 32, some 64, some 32, some 32, some 32, some 32, some 32, some 67, some 32, some 32]),
  ([0, 1, 0, 2, 1, 3, 2, 1, 3, 3], [some 68, some 68, some 68, some 69, some 32, some 32, some 69, some 68, some 32, some 32, some 32, some 68, some 68, some 32, some 32, some 69, some 32, some 32, some 68, some 32, some 32, some 32, some 32, some 70, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 3, 2, 1, 3, 3, 2, 1], [some 71, some 32, some 71, some 32, some 71, some 71, some 71, some 32, some 32, some 72, some 32, some 71, some 32, some 72, some 32, some 32, some 73, some 32, some 32, some 32, some 72, some 32, some 71, some 32, some 32, some 32, some 32, some 32]),
  ([0, 1, 0, 2, 1, 2, 2, 3, 2, 3], [some 14, some 14, some 14, some 14]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 3, 2], [some 19, some 19, some 74, some 19, some 19, some 19, some 19, some 75]),
  ([0, 1, 0, 2, 1, 3, 2, 3, 2, 2], [some 41, some 41, some 41, some 41]),
  ([0, 1, 0, 3, 2, 1, 3, 2, 2, 2], []),
  ([0, 1, 0, 2, 2, 1, 2, 3, 2, 3], [some 14, some 14, some 14, some 14, some 14]),
  ([0, 1, 0, 2, 2, 1, 3, 2, 3, 2], [some 19, some 19, some 19, some 19, some 19]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 3, 3], [some 28, some 76, some 28, some 77]),
  ([0, 1, 0, 2, 1, 3, 2, 3, 3, 2], [some 78, some 79, some 78, some 80]),
  ([0, 1, 0, 3, 2, 1, 3, 3, 2, 2], [some 71]),
  ([0, 1, 0, 2, 1, 2, 3, 3, 2, 3], [some 81, some 82, some 82, some 82]),
  ([0, 1, 0, 2, 1, 3, 3, 2, 3, 2], [some 83, some 84, some 54, some 54]),
  ([0, 1, 0, 3, 3, 2, 1, 3, 2, 2], [some 85]),
  ([0, 1, 0, 2, 1, 3, 2, 3, 3, 3], [some 86])
]

private theorem entries_cover : entries.map Prod.fst = sixExcessUnsignedOrders 4 := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem checked_entry (entry : List Nat × List (Option Nat)) (known : entry ∈ entries) :
    checkShorteningBatch recipes exceptions (sixExcessBatch Strands5.model entry.1) entry.2 = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every signing that passes the test either has a checked shortening
or is one of the recorded exceptions. -/
theorem shorten_of_passes (w : BraidWord 4) (signedMember : w ∈ sixExcessSignedWords 4)
    (passes : unitAtTwo Strands5.model w = true) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    w ∈ exceptions ∨ IsUnknot ⟨4,w⟩ ∨ ∃ small : Braid, MarkovEquivalent ⟨4,w⟩ small ∧
      small.gaps < 4 ∧ small.word.length ≤ small.gaps+6 := by
  have order := (mem_sixExcessSignedWords_iff w).mp signedMember |>.1
  rw [← entries_cover] at order
  obtain ⟨⟨is,refs⟩,known,same⟩ := List.mem_map.mp order
  change is = unsigned w at same
  subst is
  exact checkShorteningBatch_sound recipes exceptions _ refs (checked_entry _ known) w
    (mem_sixExcessBatch Strands5.model w signedMember passes) knot unit

end Jones.OverlapPartition.SixExcess5
