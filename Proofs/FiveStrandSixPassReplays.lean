import Proofs.FiveStrandSixPass

/-! Markov paths from the 26 surviving six-pass representatives to the one-strand unknot. -/

namespace Jones.FiveStrandSixPass

open BraidMarkovReplayWithCuts

private def artin (gaps : Nat) (edits : List (BraidReduction.Edit gaps)) : Edit :=
  .markov (.fixed gaps edits)

private def replayTable : List (Masks × List Edit) := [
  ((0,0,8), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1,
      .cycle 5, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 13,
      .braid 0 0 1, .cycle 16, .cancel 0 1, .braid 0 0 6, .cycle 15, .cancel 0 0, .cycle 13,
      .cancel 0 0],
    .singleton 10,
    artin 3 [.cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 4, .cancel 0 2],
    .singleton 4,
    artin 2 [.cycle 4, .cancel 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((0,0,12), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1,
      .braid 0 0 1, .cycle 19, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .braid 0 0 1, .cycle 15, .cancel 0 0, .cycle 12, .cancel 0 1],
    .singleton 6,
    artin 3 [.cycle 1, .cancel 0 0],
    .singleton 8,
    artin 2 [.braid 0 0 0, .cycle 7, .cancel 0 0, .cycle 5, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,1,0), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .cycle 3, .braid 1 1 2, .cycle 20, .braid 0 0 0, .cycle 20,
      .cancel 0 1, .braid 0 0 1, .cycle 19, .cancel 0 0, .cycle 15, .cancel 2 2],
    .singleton 14,
    artin 3 [.braid 0 0 1, .cycle 13, .braid 0 0 0, .cycle 13, .cancel 0 1, .braid 0 0 1,
      .cycle 12, .cancel 0 0, .cycle 9, .cancel 0 1],
    .singleton 6,
    artin 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,1,8), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .cycle 3, .braid 1 1 2, .cycle 20, .braid 0 0 0, .cycle 20,
      .cancel 0 1, .braid 0 0 1, .cycle 19, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2,
      .braid 0 0 0, .cycle 2, .cancel 0 1, .braid 0 0 1, .cycle 15, .cancel 0 0, .cycle 12,
      .cancel 0 1],
    .singleton 6,
    artin 3 [.cycle 1, .cancel 0 0],
    .singleton 8,
    artin 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,4,14), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .cycle 18, .braid 1 1 2, .cycle 4, .braid 0 0 0, .cycle 20,
      .cancel 0 1, .cycle 2, .braid 0 1 1, .cycle 17, .cancel 0 2, .braid 0 0 2, .cycle 15,
      .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 1, .cycle 14, .cancel 0 1,
      .braid 0 0 4, .cycle 12, .cancel 1 1, .cycle 11, .cancel 0 1],
    .singleton 7,
    artin 3 [.cycle 1, .cancel 0 1],
    .singleton 5,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((0,5,0), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .cycle 18, .braid 1 1 2, .cycle 4, .braid 0 0 0, .cycle 20,
      .cancel 0 1, .cycle 2, .braid 0 1 1, .cycle 17, .cancel 0 2, .cycle 3, .braid 1 1 3,
      .cycle 5, .braid 0 0 1, .cycle 15, .cancel 0 2, .cycle 3, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 12, .cancel 0 1, .cycle 2, .braid 0 0 0,
      .cycle 6, .cancel 3 5, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 4, .braid
      1 1 1],
    .singleton 1,
    artin 3 [.cycle 6, .cancel 0 0],
    .singleton 3,
    artin 2 [.braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,5,8), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 2, .cycle 1, .braid 0 0 1, .cycle 18, .cancel 0 1, .braid 0 0 4,
      .cycle 16, .cancel 0 1, .cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 9,
      .braid 0 0 1, .cycle 2, .cancel 0 3, .cycle 8, .cancel 0 1],
    .singleton 8,
    artin 3 [.cycle 8, .cancel 0 0],
    .singleton 1,
    artin 2 [.cycle 4, .cancel 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((0,5,10), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 2, .cycle 12, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 13,
      .braid 0 0 1, .cycle 2, .cancel 0 4, .cycle 11, .cancel 0 2],
    .singleton 11,
    artin 3 [.cycle 11, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 1, .cycle 10,
      .cancel 0 0, .cycle 6, .cancel 1 2],
    .singleton 5,
    artin 2 [.cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,5,14), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 2, .cycle 1, .braid 0 0 1, .cycle 18, .cancel 0 1, .braid 0 0 4,
      .cycle 16, .cancel 0 1, .cycle 14, .cancel 0 2],
    .singleton 10,
    artin 3 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel
      0 1, .cycle 5, .cancel 0 1],
    .singleton 5,
    artin 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,7,0), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .cycle 3, .braid 1 1 2, .cycle 20, .braid 0 0 0, .cycle 20,
      .cancel 0 1, .cycle 17, .braid 1 1 1, .cycle 2, .cancel 0 1, .cycle 4, .braid 0 0 1,
      .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1, .braid 0 0 0, .cycle 15, .cancel 0 0,
      .cycle 3, .braid 0 0 0, .cycle 12, .cancel 0 1, .braid 0 0 1, .cycle 9, .cancel 1 2,
      .braid 2 2 5],
    .singleton 1,
    artin 3 [.cycle 8, .cancel 0 0],
    .singleton 5,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,8,4), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1, .braid 0
      0 1, .cycle 18, .cancel 0 1, .cycle 16, .cancel 0 2],
    .singleton 11,
    artin 3 [.braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7, .braid 0
      0 0, .cycle 2, .cancel 0 1, .cycle 7, .cancel 0 1],
    .singleton 7,
    artin 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,8,8), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1, .braid 0
      0 1, .cycle 18, .cancel 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 2,
      .cancel 0 0, .cycle 8, .braid 1 1 2, .cycle 2, .cancel 0 3, .cycle 10, .cancel 0 1],
    .singleton 8,
    artin 3 [.cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5, .cancel 0 1],
    .singleton 5,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((0,8,12), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1, .braid 0
      0 1, .cycle 18, .cancel 0 1, .cycle 16, .cancel 0 2],
    .singleton 11,
    artin 3 [.braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0,
      .cycle 12, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 4,
      .cancel 1 2],
    .singleton 5,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,8,14), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1, .braid 0
      0 1, .cycle 18, .cancel 0 1, .cycle 16, .cancel 0 2],
    .singleton 11,
    artin 3 [.braid 0 0 1, .cycle 13, .braid 0 0 0, .cycle 13, .cancel 0 1, .braid 0 0 1,
      .cycle 12, .cancel 0 0, .cycle 9, .cancel 0 1],
    .singleton 7,
    artin 2 [.braid 0 0 0, .cycle 7, .cancel 0 0, .cycle 5, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,9,4), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0
      0, .cycle 13, .braid 0 0 1, .cycle 18, .cancel 0 1, .braid 0 0 3, .cycle 16, .cancel 1
      1, .cycle 3, .braid 0 0 0, .cycle 13, .cancel 0 2, .cycle 1, .braid 0 0 1, .cycle 11,
      .cancel 1 2, .cycle 5, .braid 0 0 2, .cycle 10, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .singleton 8,
    artin 3 [.cycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle
      1, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .singleton 3,
    artin 2 [.braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,9,8), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 13, .braid 0 0 1, .cycle 2, .braid 0 0 1, .cycle 2, .cancel 0 2, .cycle 3,
      .braid 0 0 2, .cycle 18, .braid 0 0 0, .cycle 18, .cancel 0 1, .braid 0 0 1, .cycle
      16, .cancel 0 1, .cycle 12, .cancel 2 4],
    .singleton 12,
    artin 3 [.cycle 6, .braid 0 0 0, .cycle 2, .cancel 0 1, .braid 0 0 0, .cycle 10, .cancel
      0 0, .cycle 6, .cancel 0 2],
    .singleton 5,
    artin 2 [.cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,10,4), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1, .braid 0
      0 1, .cycle 18, .cancel 0 1, .cycle 16, .cancel 0 2],
    .singleton 11,
    artin 3 [.braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7, .braid 0
      0 0, .cycle 11, .cancel 0 1, .braid 0 0 1, .cycle 10, .cancel 0 0, .cycle 7, .cancel 0
      1],
    .singleton 5,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((0,11,4), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0
      0, .cycle 13, .braid 0 0 1, .cycle 18, .cancel 0 1, .cycle 2, .braid 0 0 0, .cycle 14,
      .cancel 0 3, .cycle 7, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .cycle 7, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 9,
      .braid 0 0 1, .cycle 2, .cancel 0 2, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 3,
      .braid 0 0 3],
    .singleton 1,
    artin 3 [.cycle 10, .cancel 0 0, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle
      2, .braid 0 0 1],
    .singleton 1,
    artin 2 [.cycle 5, .cancel 0 0, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((0,13,4), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0
      0, .cycle 13, .braid 0 0 1, .cycle 18, .cancel 0 1, .braid 0 0 3, .cycle 16, .cancel 1
      1, .cycle 3, .braid 0 0 0, .cycle 13, .cancel 0 2, .cycle 1, .braid 0 0 1, .cycle 11,
      .cancel 1 2, .cycle 5, .braid 0 0 2, .cycle 11, .braid 0 0 0],
    .singleton 1,
    artin 3 [.cycle 10, .cancel 0 0, .cycle 8, .cancel 0 0],
    .singleton 2,
    artin 2 [.cycle 4, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((0,13,8), [
    artin 4 [.braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel
      0 0, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0
      0, .cycle 13, .braid 0 0 1, .cycle 18, .cancel 0 1, .braid 0 0 3, .cycle 16, .cancel 1
      1, .cycle 14, .cancel 0 2],
    .singleton 10,
    artin 3 [.cycle 1, .braid 0 0 0, .cycle 11, .cancel 0 1, .braid 0 0 1, .cycle 10,
      .cancel 0 0, .cycle 7, .cancel 1 1],
    .singleton 5,
    artin 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((1,8,1), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 9, .braid 0 0 1, .cycle 19, .braid 0 0 1, .cycle 19, .cancel 0 2,
      .cycle 6, .braid 0 0 0, .cycle 17, .cancel 0 2, .braid 0 0 3, .cycle 16, .braid 0 0 0,
      .cycle 16, .cancel 0 1, .cycle 4, .braid 0 0 2, .cycle 14, .cancel 0 1, .braid 0 0 5,
      .cycle 13, .cancel 0 0, .cycle 4, .braid 0 0 0, .cycle 11, .braid 0 0 0],
    .singleton 1,
    artin 3 [.cycle 10, .cancel 0 0, .cycle 8, .cancel 0 0],
    .singleton 1,
    artin 2 [.cycle 4, .cancel 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((1,8,4), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1,
      .braid 0 0 1, .cycle 19, .cancel 0 0, .cycle 4, .braid 0 0 0, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 1, .cycle 10, .braid 0 0 0, .cycle 2, .cancel 0 1, .braid 0 0 0,
      .cycle 2, .cancel 0 0, .cycle 9, .cancel 0 0],
    .singleton 4,
    artin 3 [.cycle 6, .cancel 0 0],
    .singleton 0,
    artin 2 [.cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((1,10,1), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 14, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .braid 0 0
      0, .cycle 19, .cancel 0 2, .cycle 1, .braid 0 0 1, .cycle 18, .cancel 0 1, .braid 0 0
      3, .cycle 17, .cancel 0 0, .cycle 6, .braid 0 0 0],
    .markov (.flype 9 2 12 true),
    artin 4 [.cycle 12, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 3, .braid 0 0 0],
    .markov (.exchange 1 6 false),
    artin 4 [.braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 14,
      .cancel 0 1, .braid 0 0 1, .cycle 13, .cancel 0 0, .cycle 7, .braid 0 0 0, .cycle 2,
      .cancel 0 2, .cycle 6, .braid 0 0 0],
    .singleton 1,
    artin 3 [.cancel 0 0],
    .singleton 0,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((1,10,4), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1,
      .braid 0 0 1, .cycle 19, .cancel 0 0, .cycle 12, .braid 1 1 3, .cycle 1, .braid 0 0
      3],
    .singleton 1,
    artin 3 [.cycle 13, .braid 0 0 0, .cycle 15, .braid 0 0 0, .cycle 15, .cancel 0 1,
      .braid 0 0 1, .cycle 14, .cancel 0 0, .cycle 11, .cancel 0 1, .cycle 10, .braid 0 0 0,
      .cycle 9, .cancel 0 1, .cycle 8, .braid 0 0 0, .cycle 7, .cancel 0 1, .braid 0 0 1,
      .cycle 1, .braid 0 0 1],
    .singleton 1,
    artin 2 [.cycle 5, .cancel 0 0, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cancel 0 0],
    .singleton 0]),
  ((1,10,7), [
    artin 4 [.braid 0 0 2, .cycle 21, .braid 0 0 1, .cycle 21, .braid 0 0 1, .cycle 21,
      .cancel 0 2, .cycle 3, .braid 1 1 3, .cycle 20, .braid 0 0 0, .cycle 20, .cancel 0 1,
      .braid 0 0 1, .cycle 19, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 14, .braid 0 0 2,
      .cycle 15, .cancel 0 2, .cycle 7, .braid 0 0 0, .cycle 12, .cancel 0 3, .cycle 2,
      .braid 0 0 2, .cycle 11, .cancel 0 2, .cycle 5, .braid 0 0 0, .cycle 11, .braid 0 0
      0],
    .singleton 1,
    artin 3 [.cycle 10, .cancel 0 0, .cycle 8, .cancel 0 0],
    .singleton 1,
    artin 2 [.braid 0 0 0, .cycle 5, .cancel 0 0, .braid 0 0 0],
    .singleton 1,
    artin 1 [.cycle 1, .cancel 0 0],
    .singleton 0]),
  ((2,5,10), [
    artin 4 [.cycle 3, .braid 1 1 3, .cycle 22, .braid 0 0 0, .cycle 21, .braid 0 0 1,
      .cycle 21, .cancel 0 2, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 2, .braid 0 0 0,
      .cycle 2, .cancel 0 2, .cycle 12, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 13,
      .braid 0 0 1, .cycle 15, .cancel 0 2, .cycle 6, .braid 0 0 2, .cycle 4, .braid 0 0 0,
      .cycle 14, .cancel 0 1, .cycle 6, .braid 0 0 2, .cycle 2, .braid 0 0 1, .cycle 10,
      .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 1, .braid 0 0 1, .cycle 9, .braid 0 0 1,
      .cycle 10, .cancel 0 1, .cycle 2, .braid 0 0 0],
    .singleton 1,
    artin 3 [.cycle 1, .cancel 0 0],
    .singleton 6,
    artin 2 [.cycle 5, .cancel 0 0],
    .singleton 2,
    artin 1 [.cancel 0 0],
    .singleton 0]),
]

def replayedMasks : List Masks := replayTable.map Prod.fst

set_option maxHeartbeats 3000000 in
private theorem replays_checked : replayTable.all (fun (m,edits) =>
    checkTo (braid m) atUnknot edits) = true := by
  decide +kernel

theorem isUnknot_of_replayed {m : Masks} (member : m ∈ replayedMasks) : IsUnknot (braid m) := by
  obtain ⟨⟨source,edits⟩,row,equal⟩ := List.mem_map.mp member
  change source = m at equal
  subst source
  exact isUnknot_of_replay (List.all_eq_true.mp replays_checked (m,edits) row)

end Jones.FiveStrandSixPass
