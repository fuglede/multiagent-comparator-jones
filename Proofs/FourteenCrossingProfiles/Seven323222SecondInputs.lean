import Proofs.FourteenCrossingProfiles.Seven323222Representatives
import Proofs.FourteenCrossingSevenSigningBatches

/-! Exact signing batches and checked replay data for the second representative. -/

namespace Jones.FourteenCrossing.Seven323222.Second

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def suffixes : List (BraidWord 6) := [
  [m 5, p 4, p 3, p 2, p 1, p 2],
  [p 5, m 4, p 3, p 2, p 1, p 2],
  [m 5, p 4, m 3, p 2, p 1, p 2],
  [p 5, m 4, m 3, p 2, p 1, p 2],
  [m 5, p 4, p 3, m 2, p 1, p 2],
  [p 5, m 4, p 3, m 2, p 1, p 2],
  [m 5, p 4, m 3, m 2, p 1, p 2],
  [p 5, m 4, m 3, m 2, p 1, p 2],
  [m 5, p 4, p 3, p 2, m 1, p 2],
  [p 5, m 4, p 3, p 2, m 1, p 2],
  [m 5, p 4, m 3, p 2, m 1, p 2],
  [p 5, m 4, m 3, p 2, m 1, p 2],
  [m 5, p 4, p 3, m 2, m 1, p 2],
  [p 5, m 4, p 3, m 2, m 1, p 2],
  [m 5, p 4, m 3, m 2, m 1, p 2],
  [p 5, m 4, m 3, m 2, m 1, p 2],
  [m 5, p 4, p 3, p 2, p 1, m 2],
  [p 5, m 4, p 3, p 2, p 1, m 2],
  [m 5, p 4, m 3, p 2, p 1, m 2],
  [p 5, m 4, m 3, p 2, p 1, m 2],
  [m 5, p 4, p 3, m 2, p 1, m 2],
  [p 5, m 4, p 3, m 2, p 1, m 2],
  [m 5, p 4, m 3, m 2, p 1, m 2],
  [p 5, m 4, m 3, m 2, p 1, m 2],
  [m 5, p 4, p 3, p 2, m 1, m 2],
  [p 5, m 4, p 3, p 2, m 1, m 2],
  [m 5, p 4, m 3, p 2, m 1, m 2],
  [p 5, m 4, m 3, p 2, m 1, m 2],
  [m 5, p 4, p 3, m 2, m 1, m 2],
  [p 5, m 4, p 3, m 2, m 1, m 2],
  [m 5, p 4, m 3, m 2, m 1, m 2],
  [p 5, m 4, m 3, m 2, m 1, m 2]
]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 5, p 4, m 3, m 2, m 5, p 4, p 3, m 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 5, p 4, m 3, m 2, m 5, p 4, p 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 5, p 4, p 3, m 2, m 5, p 4, m 3, m 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 5, p 4, p 3, m 2, m 5, p 4, m 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, m 3, m 2, p 5, m 4, m 3, p 2, p 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, m 3, m 2, p 5, m 4, p 3, p 2, p 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, m 3, p 2, p 5, m 4, p 3, m 2, p 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, m 3, p 2, p 5, m 4, p 3, p 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, m 3, p 2, p 5, m 4, p 3, p 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, p 3, m 2, p 5, m 4, m 3, p 2, p 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, p 3, p 2, p 5, m 4, m 3, m 2, p 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, p 3, p 2, p 5, m 4, m 3, p 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, p 3, p 2, p 5, m 4, m 3, p 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 5, m 4, p 3, p 2, p 5, m 4, p 3, m 2, p 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, m 3, m 2, m 5, p 4, m 3, p 2, m 1, p 2], .band false [p 2] [⟨5,6,.negative⟩,
  ⟨5,6,.negative⟩, ⟨4,5,.negative⟩, ⟨3,6,.negative⟩, ⟨1,4,.negative⟩, ⟨4,6,.negative⟩, ⟨5,6,.positive⟩,
  ⟨2,4,.positive⟩, ⟨0,5,.positive⟩, ⟨4,5,.positive⟩, ⟨0,4,.positive⟩, ⟨0,2,.positive⟩] [.trim 3, .trim 1, .turn 0
  1, .rewrite 0 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9,
  .rewrite 2 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn
  0 7, .rewrite 4 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite 5 [], .rewrite 4 [⟨2,4,.positive⟩,
  ⟨0,2,.positive⟩], .rewrite 3 [⟨3,4,.negative⟩, ⟨0,1,.positive⟩], .rewrite 7 [⟨3,4,.negative⟩, ⟨0,2,.positive⟩],
  .rewrite 7 [⟨3,4,.negative⟩, ⟨0,2,.positive⟩], .rewrite 7 [⟨2,3,.negative⟩, ⟨2,4,.positive⟩], .rewrite 1
  [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .rewrite 5 [⟨1,2,.positive⟩, ⟨1,4,.negative⟩], .rewrite 3 [⟨0,4,.positive⟩,
  ⟨2,4,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, m 3, m 2, m 5, p 4, p 3, m 2, p 1, p 2], .band false [p 5, p 4, p 2, p 0, p 4,
  p 5, p 4, p 3, p 2, m 3, m 4, m 5, p 1, p 5, p 3, p 2, m 3, p 1, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p
  4, p 3, m 4, m 5, p 2, p 1, p 0, p 5, p 3, p 2, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 0, p 4, p 3, p 1, p 2, p
  1, m 0] [⟨0,1,.positive⟩, ⟨5,6,.positive⟩, ⟨4,5,.positive⟩, ⟨1,6,.positive⟩, ⟨4,5,.positive⟩, ⟨3,6,.positive⟩,
  ⟨2,3,.negative⟩, ⟨0,4,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩] [.rewrite 5 [⟨2,6,.negative⟩,
  ⟨3,6,.positive⟩], .rewrite 8 [⟨4,5,.positive⟩, ⟨1,6,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨1,6,.positive⟩],
  .rewrite 9 [⟨1,2,.negative⟩, ⟨4,5,.positive⟩], .rewrite 1 [⟨1,6,.positive⟩, ⟨4,5,.positive⟩], .rewrite 1
  [⟨3,6,.positive⟩, ⟨4,5,.positive⟩], .rewrite 1 [⟨0,5,.negative⟩, ⟨4,5,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,
  ⟨4,5,.positive⟩], .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 7 [⟨1,2,.negative⟩, ⟨0,5,.negative⟩],
  .rewrite 2 [⟨0,1,.positive⟩, ⟨4,5,.positive⟩], .rewrite 9 [⟨1,5,.positive⟩, ⟨0,5,.negative⟩], .trim 0, .rewrite
  1 [⟨4,5,.positive⟩, ⟨2,3,.negative⟩], .rewrite 2 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
  [⟨0,5,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,5,.positive⟩, ⟨3,4,.positive⟩], .rewrite 6 [⟨0,1,.negative⟩,
  ⟨2,3,.negative⟩], .rewrite 1 [⟨0,5,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨2,5,.positive⟩, ⟨3,5,.negative⟩],
  .trim 2, .turn 3 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, m 3, m 2, m 5, p 4, p 3, p 2, m 1, m 2], .band false [m 2, m 3, p 5, m 4, m 5,
  p 5, p 4, p 3, p 2, m 1, m 2, m 3, m 4, m 5, p 3, m 2, m 3, m 5, p 3, p 2, m 1, m 2, m 3, m 3, m 4, p 4, p 3, p
  2, p 1, m 0, m 1, m 2, m 3, m 4, m 0, m 1] [⟨0,1,.negative⟩, ⟨0,2,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.negative⟩,
  ⟨2,6,.negative⟩, ⟨2,5,.positive⟩, ⟨5,6,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨1,6,.positive⟩] [.rewrite
  4 [⟨5,6,.positive⟩, ⟨2,6,.negative⟩], .rewrite 5 [⟨0,6,.negative⟩, ⟨1,6,.positive⟩], .trim 1, .rewrite 1
  [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .trim 3, .rewrite 5 [⟨1,4,.negative⟩, ⟨0,4,.negative⟩], .rewrite 4
  [⟨3,4,.positive⟩, ⟨1,3,.negative⟩], .rewrite 3 [⟨2,4,.negative⟩, ⟨1,2,.positive⟩], .turn 4 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, m 3, p 2, m 5, p 4, p 3, m 2, m 1, p 2], .band false [p 5, p 4, p 2, p 3, p 2,
  p 1, m 2, m 3, p 5, p 3, p 1, p 2, p 1, p 0, m 1, m 2, p 4, p 2, p 1, p 0, m 1, p 3, p 2] [⟨1,3,.negative⟩,
  ⟨3,4,.negative⟩, ⟨0,6,.negative⟩, ⟨2,3,.negative⟩, ⟨4,5,.negative⟩, ⟨1,6,.negative⟩, ⟨1,5,.positive⟩,
  ⟨0,1,.positive⟩, ⟨5,6,.positive⟩, ⟨1,2,.positive⟩, ⟨0,4,.positive⟩, ⟨5,6,.positive⟩, ⟨2,4,.positive⟩,
  ⟨1,5,.positive⟩] [.rewrite 0 [⟨1,4,.negative⟩, ⟨1,3,.negative⟩], .rewrite 5 [⟨5,6,.positive⟩, ⟨1,6,.negative⟩],
  .rewrite 8 [⟨1,4,.negative⟩, ⟨4,5,.positive⟩], .turn 0 1, .rewrite 0 [⟨1,3,.negative⟩, ⟨4,5,.positive⟩],
  .rewrite 1 [⟨0,6,.negative⟩, ⟨4,5,.positive⟩], .turn 0 13, .rewrite 2 [⟨2,3,.negative⟩, ⟨4,5,.positive⟩], .turn
  0 12, .rewrite 3 [], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,6,.negative⟩], .rewrite 6 [⟨1,4,.negative⟩,
  ⟨1,2,.positive⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨1,2,.positive⟩], .rewrite 9 [⟨5,6,.positive⟩, ⟨0,4,.positive⟩],
  .rewrite 1 [⟨0,1,.negative⟩, ⟨0,4,.positive⟩], .trim 4, .turn 2 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, p 3, m 2, m 5, p 4, m 3, m 2, p 1, p 2], .band false [p 4, p 1, p 5, p 4, p 3,
  p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 4, p 5, p 2, p 3, p 0, p 4, p 1, p 2] [⟨3,5,.negative⟩,
  ⟨2,3,.negative⟩, ⟨0,5,.negative⟩, ⟨3,6,.positive⟩, ⟨1,3,.positive⟩, ⟨0,1,.positive⟩, ⟨2,4,.positive⟩,
  ⟨0,1,.positive⟩] [.trim 4, .trim 5, .turn 3 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, p 3, m 2, m 5, p 4, m 3, p 2, m 1, m 2], .band false [m 4, p 4, p 3, p 2, p 1,
  m 0, m 1, m 2, m 3, m 4, m 0, m 1, m 2] [⟨0,6,.negative⟩, ⟨5,6,.negative⟩, ⟨0,3,.negative⟩, ⟨0,2,.negative⟩,
  ⟨2,5,.negative⟩, ⟨4,5,.positive⟩, ⟨0,1,.positive⟩, ⟨1,5,.positive⟩, ⟨0,1,.positive⟩, ⟨1,4,.positive⟩] [.trim 3,
  .rewrite 0 [⟨0,4,.negative⟩, ⟨0,2,.negative⟩], .trim 2, .rewrite 7 [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite
  7 [⟨2,3,.positive⟩, ⟨2,4,.negative⟩], .rewrite 2 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 7
  [⟨1,2,.positive⟩, ⟨1,4,.negative⟩], .rewrite 5 [⟨0,4,.negative⟩, ⟨1,2,.positive⟩], .rewrite 2 [⟨1,3,.positive⟩,
  ⟨2,3,.positive⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨0,4,.negative⟩],
  .rewrite 7 [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨1,2,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, p 3, p 2, m 5, p 4, m 3, m 2, m 1, p 2], .band false [p 4, p 3, p 5, p 4, p 3,
  p 2, p 1, m 2, m 3, p 1, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p 2, p 3, p 2, p 1, p 0, p 0, m 1, m 2, p 4, p
  3, p 1, p 0, m 1, p 2] [⟨2,3,.negative⟩, ⟨4,5,.positive⟩, ⟨1,6,.positive⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩,
  ⟨3,4,.negative⟩, ⟨4,6,.positive⟩, ⟨1,3,.positive⟩, ⟨4,6,.positive⟩, ⟨3,4,.positive⟩] [.trim 5, .turn 0 7,
  .rewrite 0 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,5,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8,
  .rewrite 2 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 3 [⟨0,4,.negative⟩, ⟨3,4,.positive⟩], .turn
  0 6, .rewrite 4 [], .trim 0, .turn 2 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 5, p 4, p 3, p 2, m 5, p 4, p 3, m 2, m 1, m 2], .band false [p 5, p 4, p 1, p 3, p 2,
  m 3, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 4, p 2, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 5, p
  3, p 1, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 4, p 2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3]
  [⟨2,3,.negative⟩, ⟨5,6,.positive⟩, ⟨1,3,.positive⟩, ⟨2,5,.positive⟩, ⟨1,6,.positive⟩, ⟨2,4,.positive⟩,
  ⟨1,6,.positive⟩, ⟨0,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,5,.negative⟩] [.trim 0, .rewrite 2 [⟨4,5,.positive⟩,
  ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 4 [⟨0,5,.positive⟩, ⟨1,3,.positive⟩],
  .rewrite 1 [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .trim 3, .rewrite 0 [⟨1,4,.positive⟩, ⟨1,3,.negative⟩], .rewrite
  6 [⟨1,2,.negative⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,4,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 5, m 4, m 3, m 2, p 5, m 4, m 3, p 2, p 1, m 2], .band false [p 4, p 3, p 2, p 1, p 0,
  m 1, m 2, m 3, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 0, p 2, p 1, m 2] [⟨0,3,.negative⟩,
  ⟨1,2,.negative⟩, ⟨2,4,.negative⟩, ⟨4,5,.negative⟩, ⟨5,6,.positive⟩, ⟨3,4,.positive⟩, ⟨0,5,.positive⟩,
  ⟨3,4,.positive⟩] [.trim 6, .turn 5 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 5, m 4, m 3, p 2, p 5, m 4, m 3, m 2, p 1, p 2], .band false [p 3, p 4, p 3, p 2, m 3,
  m 4, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 0, p 4, p 3, p 2, m 3, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m
  4, m 5, p 0, p 5, p 4, p 1, p 3, p 2, p 1, p 0, m 1, m 3, p 0, p 3, p 4, m 5, m 0, p 1, m 0, m 0]
  [⟨2,4,.negative⟩, ⟨2,5,.negative⟩, ⟨1,3,.negative⟩, ⟨3,5,.negative⟩, ⟨5,6,.positive⟩, ⟨2,3,.positive⟩,
  ⟨0,5,.positive⟩, ⟨5,6,.positive⟩, ⟨3,4,.positive⟩, ⟨0,3,.positive⟩] [.trim 1, .rewrite 5 [⟨0,3,.positive⟩,
  ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨1,2,.positive⟩],
  .rewrite 7 [⟨0,1,.negative⟩, ⟨0,3,.positive⟩], .trim 3]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 5, m 4, m 3, p 2, p 5, m 4, m 3, p 2, m 1, m 2], .band false [p 5, p 2, p 3, p 2, p 1,
  p 0, m 1, m 2, m 3, p 5, p 3, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 4, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, m
  5, p 5, p 3, p 2, p 1, m 2, m 3, p 2, p 1, m 2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3, p 1, p 2, p 1, p 0, m
  1, m 2] [⟨4,6,.negative⟩, ⟨1,5,.negative⟩, ⟨0,1,.negative⟩, ⟨1,3,.negative⟩, ⟨3,5,.negative⟩, ⟨4,5,.positive⟩,
  ⟨0,2,.positive⟩, ⟨3,5,.positive⟩, ⟨2,3,.positive⟩, ⟨2,5,.positive⟩] [.trim 6, .trim 4, .rewrite 2
  [⟨3,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 4 [⟨3,4,.negative⟩, ⟨1,4,.negative⟩], .rewrite 0 [⟨1,3,.negative⟩,
  ⟨3,4,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨3,4,.negative⟩], .turn 0 7, .rewrite 2 [], .rewrite 1
  [⟨1,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 5 [⟨1,4,.negative⟩, ⟨1,3,.positive⟩], .turn 0 1, .rewrite 0
  [⟨1,2,.positive⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨0,3,.negative⟩, ⟨1,3,.positive⟩], .turn 0 5, .rewrite 2 [],
  .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 5, m 4, m 3, p 2, p 5, m 4, p 3, m 2, p 1, m 2], .band false [p 5, p 4, p 3, p 2, m 3,
  p 1, p 5, p 4, p 2, p 3, p 2, p 1, m 2, m 3, p 5, p 4, m 5, p 3, p 1, p 2, p 1, p 0, m 1, m 2, p 4, p 3, p 2, p
  1, p 0, m 1, p 5, p 3, p 2, p 1, m 0] [⟨3,6,.negative⟩, ⟨2,3,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.positive⟩,
  ⟨1,2,.positive⟩, ⟨5,6,.positive⟩, ⟨3,5,.positive⟩, ⟨1,2,.positive⟩, ⟨1,3,.negative⟩, ⟨0,4,.negative⟩] [.trim 0,
  .rewrite 7 [⟨1,2,.negative⟩, ⟨0,1,.positive⟩], .trim 3]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 5, m 4, p 3, p 2, p 5, m 4, m 3, m 2, p 1, m 2], .band false [p 3, p 2, p 4, p 3, p 2,
  p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, p 0, p 2, p 1, m 2] [⟨3,4,.negative⟩, ⟨1,5,.negative⟩, ⟨0,3,.negative⟩,
  ⟨5,6,.positive⟩, ⟨4,5,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨2,3,.positive⟩] [.trim 1]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, m 3, m 2, p 5, m 4, m 3, p 2, m 1, p 2], .band false [p 4, p 3, p 2, m 3, p 5,
  p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 5, p 4, p 1, p 0, m 1, p 3, p 2, m 3, p 2]
  [⟨2,3,.negative⟩, ⟨0,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,6,.positive⟩, ⟨0,1,.negative⟩, ⟨1,4,.negative⟩,
  ⟨5,6,.negative⟩, ⟨4,5,.positive⟩, ⟨2,4,.positive⟩, ⟨0,6,.positive⟩] [.rewrite 4 [⟨0,4,.negative⟩,
  ⟨0,1,.negative⟩], .trim 1, .rewrite 0 [⟨3,4,.positive⟩, ⟨3,5,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩,
  ⟨1,5,.negative⟩], .trim 4, .rewrite 7 [⟨1,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,4,.negative⟩,
  ⟨0,1,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, m 3, m 2, p 5, m 4, p 3, m 2, p 1, p 2], .artin [.fixed 6 [.cycle 11, .braid 0
  0 0], .flype 3 2 3 true, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, m 3, m 2, p 5, m 4, p 3, p 2, m 1, m 2], .band false [m 1, m 3, p 4, p 3, m 2,
  m 3, m 4, m 3, m 5, p 5, p 4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, m 0, m 2, m 3, m 4, m 5, p 5, p 4, p
  3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, m 2, m 3, p 3, p 2, m 1, m 2, m 3, p 5, p 4, p 3, p 2, p 1, m 0, m
  1, m 2, m 3, m 4, m 5, m 3, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 5, m 0, m 1] [⟨0,2,.negative⟩,
  ⟨2,3,.negative⟩, ⟨3,6,.negative⟩, ⟨4,5,.positive⟩, ⟨1,5,.positive⟩, ⟨1,2,.positive⟩] [.trim 6]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, m 3, p 2, p 5, m 4, p 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 11, .braid 0
  0 0], .flype 3 2 3 true, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, p 3, m 2, p 5, m 4, m 3, m 2, p 1, p 2], .artin [.fixed 6 [.cycle 11, .braid 0
  0 0], .flype 3 2 3 true, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, p 3, m 2, p 5, m 4, m 3, p 2, m 1, m 2], .band false [m 5, p 3, p 2, p 1, m 0,
  m 1, m 2, m 3, m 0, m 1, m 2] [⟨0,5,.negative⟩, ⟨4,6,.negative⟩, ⟨0,3,.negative⟩, ⟨0,2,.negative⟩,
  ⟨2,4,.negative⟩, ⟨5,6,.positive⟩, ⟨0,1,.positive⟩, ⟨5,6,.positive⟩, ⟨1,4,.positive⟩, ⟨0,4,.positive⟩] [.trim 3,
  .rewrite 6 [⟨3,4,.negative⟩, ⟨0,3,.positive⟩], .rewrite 3 [⟨2,3,.negative⟩, ⟨0,3,.negative⟩], .trim 2, .rewrite
  0 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 7 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, p 3, p 2, p 5, m 4, m 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 11, .braid 0
  0 0], .flype 3 2 3 true, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 5, m 4, p 3, p 2, p 5, m 4, p 3, m 2, m 1, m 2], .artin [.fixed 6 [.cycle 11, .braid 0
  0 0], .flype 3 2 3 true, .fixed 6 [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 13, .cancel 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 5, p 4, m 3, m 2, m 5, p 4, p 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 5, p 4, p 3, m 2, m 5, p 4, m 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 5, m 4, m 3, m 2, p 5, m 4, m 3, m 2, p 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 5, m 4, m 3, m 2, p 5, m 4, m 3, p 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 5, m 4, m 3, p 2, p 5, m 4, m 3, m 2, m 1, p 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 5, m 4, m 3, p 2, p 5, m 4, p 3, m 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 5, m 4, p 3, p 2, p 5, m 4, m 3, m 2, m 1, m 2], .artin [.fixed 6 [.cycle 1, .braid 0 0
  0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩
]

private def codes : List Nat := [
  1922266599908643, 1619391493316390, 1922404453573683, 1619529346981430, 1594448895403105,
  1897186143503509, 1596103134556776, 1920484165877473, 1617609059285220, 1897323997168549,
  1596240988221816, 1920622019542513, 1617746912950260, 1898978236322220, 1617737191412005,
  1596093408191712, 1920474439512409, 1619391430565676, 1596231261856752, 1920612293177449,
  1619529284230716, 1922266532331120, 1897324001993161, 1596240993046428, 1920622024367125,
  1898978241146832, 1899116094811872, 1617746980525417, 1596103197305124, 1920484228625821,
  1619401219679088, 1596241050970164, 1920622082290861, 1619539073344128, 1922276321444532,
  1619391493314024, 1619529346979064, 1596241055794776, 1920622087115473, 1619539078168740,
  1922276326269144, 1922414179934184
]

def checkBatch (i : Nat) : Bool :=
  checkSevenExactBatch second 8 suffixes codes i

def checkReplay (i : Nat) : Bool := replays[i]?.any SevenShortening.check

theorem checkBatch_eq : checkBatch =
    checkSevenExactBatch second 8 suffixes (sevenShorteningCodes replays []) := by
  have codeMatches : codes = sevenShorteningCodes replays [] := by decide +kernel
  funext i
  change checkSevenExactBatch second 8 suffixes codes i = _
  rw [codeMatches]

theorem suffixes_eq : sevenSigningSuffixes second 8 = suffixes := by decide +kernel

theorem suffixes_length : suffixes.length = 32 := by decide +kernel

theorem replays_length : replays.length = 42 := by decide +kernel

end Jones.FourteenCrossing.Seven323222.Second
