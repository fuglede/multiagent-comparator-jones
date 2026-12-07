import Proofs.FourteenCrossingProfiles.Seven323222Representatives
import Proofs.FourteenCrossingSevenSigningBatches

/-! Exact signing batches and checked replay data for the first representative. -/

namespace Jones.FourteenCrossing.Seven323222.First

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def suffixes : List (BraidWord 6) := [
  [p 1, p 2, m 5, p 4, p 3],
  [m 1, p 2, m 5, p 4, p 3],
  [p 1, m 2, m 5, p 4, p 3],
  [m 1, m 2, m 5, p 4, p 3],
  [p 1, p 2, p 5, m 4, p 3],
  [m 1, p 2, p 5, m 4, p 3],
  [p 1, m 2, p 5, m 4, p 3],
  [m 1, m 2, p 5, m 4, p 3],
  [p 1, p 2, m 5, p 4, m 3],
  [m 1, p 2, m 5, p 4, m 3],
  [p 1, m 2, m 5, p 4, m 3],
  [m 1, m 2, m 5, p 4, m 3],
  [p 1, p 2, p 5, m 4, m 3],
  [m 1, p 2, p 5, m 4, m 3],
  [p 1, m 2, p 5, m 4, m 3],
  [m 1, m 2, p 5, m 4, m 3]
]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 2, m 1, m 0, m 5, p 4, m 3, m 2, m 1, m 2, m 5, p 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, m 1, m 0, m 5, p 4, m 3, p 2, m 1, m 2, m 5, p 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, m 1, m 0, m 5, p 4, p 3, m 2, m 1, m 2, m 5, p 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, m 1, m 0, m 5, p 4, p 3, p 2, m 1, m 2, m 5, p 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, m 1, m 0, p 5, m 4, m 3, m 2, p 1, p 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 2, m 1, m 0, p 5, m 4, m 3, p 2, p 1, p 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 2, m 1, m 0, p 5, m 4, p 3, m 2, p 1, p 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 2, m 1, p 0, m 5, p 4, m 3, m 2, m 1, p 2, m 5, p 4, p 3], .band false [p 4, p 2, p 3]
  [⟨5,6,.negative⟩, ⟨4,5,.negative⟩, ⟨3,4,.negative⟩, ⟨4,6,.negative⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩,
  ⟨2,3,.positive⟩, ⟨0,4,.positive⟩, ⟨3,4,.positive⟩, ⟨0,3,.positive⟩, ⟨4,6,.positive⟩, ⟨0,2,.positive⟩] [.trim 1,
  .rewrite 2 [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .rewrite 3 [⟨0,1,.positive⟩, ⟨3,5,.positive⟩], .rewrite 1
  [⟨3,4,.negative⟩, ⟨3,5,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨4,5,.positive⟩], .rewrite 1 [⟨2,3,.negative⟩,
  ⟨4,5,.positive⟩], .rewrite 1 [⟨3,5,.negative⟩, ⟨3,4,.positive⟩], .trim 5, .rewrite 0 [⟨2,4,.negative⟩,
  ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 2 [⟨2,4,.positive⟩,
  ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 4
  [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite 5 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 5,
  .rewrite 6 [], .rewrite 7 [⟨3,4,.negative⟩, ⟨0,1,.positive⟩], .rewrite 7 [⟨3,4,.negative⟩, ⟨0,2,.positive⟩],
  .rewrite 7 [⟨3,4,.negative⟩, ⟨0,2,.positive⟩], .rewrite 7 [⟨2,3,.negative⟩, ⟨2,4,.positive⟩], .rewrite 1
  [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .rewrite 5 [⟨1,2,.positive⟩, ⟨1,4,.negative⟩], .rewrite 3 [⟨0,4,.positive⟩,
  ⟨2,4,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, m 2, m 1, p 0, m 5, p 4, m 3, p 2, m 1, p 2, m 5, p 4, m 3], .band false [p 4, p 3, m 4, p 5, p 4,
  p 3, p 2, p 1, m 2, m 3, m 4, m 5, p 5, p 3, p 1, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 4, p 3, p 2, m
  3, p 1, p 0, m 1, p 3, p 2, m 3] [⟨3,4,.negative⟩, ⟨2,5,.negative⟩, ⟨1,3,.negative⟩, ⟨3,6,.positive⟩,
  ⟨2,3,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨1,5,.negative⟩, ⟨5,6,.positive⟩, ⟨2,5,.positive⟩,
  ⟨2,3,.positive⟩, ⟨1,6,.positive⟩] [.trim 0, .rewrite 8 [⟨0,5,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
  [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 4 [⟨1,5,.positive⟩, ⟨4,5,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,
  ⟨4,5,.positive⟩], .rewrite 3 [⟨1,4,.negative⟩, ⟨2,3,.negative⟩], .rewrite 10 [⟨1,4,.negative⟩,
  ⟨0,5,.positive⟩], .rewrite 10 [⟨1,5,.negative⟩, ⟨4,5,.positive⟩], .rewrite 10 [⟨2,5,.negative⟩,
  ⟨1,2,.positive⟩], .rewrite 10 [⟨1,2,.negative⟩, ⟨1,5,.positive⟩], .rewrite 2 [⟨4,5,.positive⟩,
  ⟨1,2,.positive⟩], .rewrite 8 [⟨1,2,.negative⟩, ⟨0,4,.negative⟩], .rewrite 2 [⟨4,5,.positive⟩, ⟨1,4,.positive⟩],
  .rewrite 10 [⟨0,5,.positive⟩, ⟨0,4,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨0,1,.negative⟩], .trim 4, .turn 1
  0]⟩,
  ⟨[p 0, p 0, m 2, m 1, p 0, m 5, p 4, m 3, p 2, p 1, m 2, m 5, p 4, p 3], .band false [p 3, p 5, p 4, m 5, p 0,
  p 4, p 2, p 1, m 2, p 3] [⟨0,1,.positive⟩, ⟨0,4,.positive⟩, ⟨3,4,.positive⟩, ⟨0,1,.positive⟩, ⟨4,6,.positive⟩,
  ⟨0,3,.positive⟩, ⟨2,5,.negative⟩, ⟨5,6,.negative⟩, ⟨1,2,.negative⟩, ⟨4,5,.negative⟩] [.rewrite 0
  [⟨1,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 9 [⟨3,4,.positive⟩,
  ⟨1,3,.positive⟩], .rewrite 3 [⟨4,6,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨0,1,.positive⟩],
  .rewrite 4 [⟨4,5,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1
  [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨4,6,.positive⟩,
  ⟨2,3,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩],
  .rewrite 7 [⟨4,6,.positive⟩, ⟨0,1,.positive⟩], .rewrite 2 [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .rewrite 9
  [⟨1,2,.positive⟩, ⟨0,1,.positive⟩], .trim 0, .rewrite 7 [⟨0,1,.positive⟩, ⟨3,5,.positive⟩], .rewrite 1
  [⟨0,1,.positive⟩, ⟨3,5,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,5,.positive⟩], .rewrite 2 [⟨4,5,.negative⟩,
  ⟨1,5,.negative⟩], .rewrite 8 [⟨3,4,.negative⟩, ⟨3,5,.positive⟩], .rewrite 1 [⟨1,5,.negative⟩, ⟨1,3,.positive⟩],
  .trim 5]⟩,
  ⟨[p 0, p 0, m 2, m 1, p 0, m 5, p 4, p 3, m 2, m 1, p 2, m 5, p 4, m 3], .band true [p 4, m 3, m 4, m 5, p 5, p
  4, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 4, m 5, m 0, m 1] [⟨2,4,.negative⟩, ⟨0,6,.negative⟩, ⟨0,2,.negative⟩,
  ⟨2,3,.negative⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩, ⟨0,1,.positive⟩, ⟨0,5,.positive⟩, ⟨1,2,.positive⟩,
  ⟨1,2,.positive⟩] [.trim 3, .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 7 [⟨4,5,.negative⟩,
  ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩],
  .rewrite 1 [⟨0,4,.positive⟩, ⟨2,4,.negative⟩], .turn 5 0]⟩,
  ⟨[p 0, p 0, m 2, m 1, p 0, m 5, p 4, p 3, p 2, p 1, m 2, m 5, p 4, m 3], .band false [p 5, p 3, p 4, p 3, p 2,
  p 2, m 3, p 1, p 0, m 1, p 5, p 4, m 5, p 0, p 3, p 2, p 1, m 2, m 3] [⟨2,4,.negative⟩, ⟨1,2,.negative⟩,
  ⟨3,6,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.positive⟩, ⟨0,3,.positive⟩, ⟨5,6,.positive⟩, ⟨0,5,.positive⟩] [.trim 1,
  .trim 1, .turn 3 0]⟩,
  ⟨[p 0, p 0, m 2, m 1, p 0, p 5, m 4, m 3, m 2, p 1, p 2, p 5, m 4, m 3], .band false [p 3, p 2, p 1, p 0, m 1,
  m 2, p 3, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 4, p 5, p 0, p 1, p 3, p 2, m 3] [⟨5,6,.negative⟩,
  ⟨4,5,.negative⟩, ⟨0,2,.negative⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.positive⟩,
  ⟨2,3,.positive⟩, ⟨0,4,.positive⟩, ⟨2,3,.positive⟩] [.trim 1]⟩,
  ⟨[p 0, p 0, m 2, p 1, m 0, p 5, m 4, m 3, m 2, m 1, p 2, p 5, m 4, p 3], .band false [p 5, p 4, m 5, p 3, p 1,
  p 4, p 3, m 4, p 1, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, p 3, p 2, p 4, p 3, p 2, p 1, p 0, m 1, m
  2, m 3, m 4, p 3, p 1, p 0, m 1, p 3, p 4, p 3, p 2, m 3, m 4, p 0, p 4, p 2, p 0, p 5, p 3, p 2, m 0, m 0]
  [⟨3,6,.negative⟩, ⟨4,6,.positive⟩, ⟨1,2,.positive⟩, ⟨0,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,5,.negative⟩,
  ⟨5,6,.positive⟩, ⟨1,3,.positive⟩] [.trim 4]⟩,
  ⟨[p 0, p 0, m 2, p 1, m 0, p 5, m 4, m 3, p 2, m 1, p 2, p 5, m 4, m 3], .band false [p 2, p 4, p 3, p 5, p 3,
  p 0, p 4, p 5, p 1, p 3, p 2, m 3, p 3, p 2, m 3] [⟨3,5,.negative⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩,
  ⟨5,6,.negative⟩, ⟨4,6,.positive⟩, ⟨1,2,.positive⟩, ⟨0,4,.positive⟩, ⟨2,3,.positive⟩] [.trim 0]⟩,
  ⟨[p 0, p 0, m 2, p 1, m 0, p 5, m 4, m 3, p 2, p 1, m 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, p 1, m 0, p 5, m 4, p 3, m 2, m 1, p 2, p 5, m 4, m 3], .band false [p 5, p 4, p 3, p 2, m 3,
  p 3, p 2, m 3] [⟨2,3,.negative⟩, ⟨3,5,.negative⟩, ⟨2,6,.negative⟩, ⟨2,3,.negative⟩, ⟨1,5,.negative⟩,
  ⟨5,6,.negative⟩, ⟨3,4,.positive⟩, ⟨1,2,.positive⟩, ⟨0,6,.positive⟩, ⟨4,5,.positive⟩, ⟨2,4,.positive⟩,
  ⟨0,2,.positive⟩] [.rewrite 4 [⟨1,6,.negative⟩, ⟨1,5,.negative⟩], .rewrite 11 [⟨1,6,.negative⟩,
  ⟨2,3,.negative⟩], .rewrite 11 [⟨1,6,.negative⟩, ⟨1,2,.negative⟩], .rewrite 2 [⟨1,5,.negative⟩,
  ⟨2,3,.negative⟩], .rewrite 9 [⟨1,6,.negative⟩, ⟨3,5,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,5,.negative⟩],
  .rewrite 1 [⟨1,3,.negative⟩, ⟨3,5,.negative⟩], .rewrite 4 [⟨0,6,.positive⟩, ⟨1,2,.positive⟩], .rewrite 11
  [⟨0,6,.positive⟩, ⟨3,4,.positive⟩], .rewrite 11 [⟨0,6,.positive⟩, ⟨2,3,.negative⟩], .rewrite 11
  [⟨0,6,.positive⟩, ⟨3,5,.negative⟩], .rewrite 11 [⟨0,6,.positive⟩, ⟨1,3,.negative⟩], .rewrite 11
  [⟨0,6,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨0,1,.positive⟩, ⟨1,6,.negative⟩], .trim 6, .rewrite 8
  [⟨2,3,.negative⟩, ⟨0,3,.positive⟩], .rewrite 10 [⟨2,3,.negative⟩, ⟨3,4,.positive⟩], .rewrite 10
  [⟨2,3,.negative⟩, ⟨4,5,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨3,5,.positive⟩], .turn 0 1, .rewrite 0
  [⟨0,5,.positive⟩, ⟨3,5,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,5,.positive⟩], .turn 0 10, .rewrite 2
  [⟨1,2,.negative⟩, ⟨3,5,.positive⟩], .turn 0 9, .rewrite 3 [⟨1,5,.negative⟩, ⟨3,5,.positive⟩], .turn 0 8,
  .rewrite 4 [], .turn 1 0]⟩,
  ⟨[p 0, p 0, m 2, p 1, m 0, p 5, m 4, p 3, p 2, p 1, m 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, p 1, p 0, m 5, p 4, m 3, p 2, m 1, m 2, m 5, p 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, p 1, p 0, m 5, p 4, p 3, p 2, m 1, m 2, m 5, p 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, m 2, p 1, p 0, p 5, m 4, m 3, m 2, m 1, p 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, m 2, p 1, p 0, p 5, m 4, m 3, p 2, p 1, m 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, m 3, m 2, m 1, p 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, m 3, p 2, m 1, p 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, m 3, p 2, p 1, m 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, p 3, m 2, m 1, p 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, p 3, m 2, p 1, m 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, p 3, p 2, m 1, p 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 0,
  .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 13, .braid 0 0 0]]⟩,
  ⟨[p 0, p 0, p 2, m 1, m 0, p 5, m 4, p 3, p 2, p 1, m 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, m 5, p 4, m 3, p 2, m 1, m 2, m 5, p 4, p 3], .band false [] [⟨0,1,.positive⟩,
  ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩,
  ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩,
  ⟨3,4,.positive⟩] [.turn 0 10, .rewrite 0 [⟨5,6,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩,
  ⟨2,3,.negative⟩], .turn 0 13, .rewrite 2 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩], .turn 0 12, .rewrite 3
  [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .turn 0 11, .rewrite 4 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .turn 0 10,
  .rewrite 5 [], .rewrite 4 [⟨2,3,.positive⟩, ⟨2,4,.negative⟩], .trim 3]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, m 5, p 4, p 3, m 2, m 1, m 2, m 5, p 4, p 3], .band false [p 4, p 3]
  [⟨5,6,.negative⟩, ⟨4,5,.negative⟩, ⟨1,6,.negative⟩, ⟨0,1,.negative⟩, ⟨1,4,.negative⟩, ⟨4,6,.positive⟩,
  ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨4,6,.positive⟩, ⟨3,4,.positive⟩, ⟨0,3,.positive⟩, ⟨0,3,.positive⟩] [.trim 2,
  .rewrite 3 [⟨4,5,.negative⟩, ⟨0,2,.positive⟩], .rewrite 10 [⟨4,5,.negative⟩, ⟨0,2,.positive⟩], .rewrite 10
  [⟨4,5,.negative⟩, ⟨2,3,.positive⟩], .rewrite 10 [⟨3,4,.negative⟩, ⟨3,5,.positive⟩], .rewrite 8
  [⟨1,5,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 3 [⟨2,3,.positive⟩,
  ⟨2,5,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,5,.positive⟩], .rewrite 5 [⟨0,5,.positive⟩, ⟨0,1,.negative⟩],
  .rewrite 6 [⟨0,5,.positive⟩, ⟨2,5,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,5,.positive⟩], .rewrite 1
  [⟨3,4,.negative⟩, ⟨0,5,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨0,5,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, m 5, p 4, p 3, p 2, m 1, m 2, m 5, p 4, m 3], .band false [p 5, p 4, p 3, m 4, m 5,
  p 1, p 4, p 3, m 4, p 2, p 5, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 3, p 4, p 3, p 2, p 1, m 2, m 3, m 4, p 1, p
  4, p 3, p 2, p 1, p 0, p 0, m 1, m 2, m 3] [⟨3,4,.negative⟩, ⟨4,6,.positive⟩, ⟨1,2,.positive⟩, ⟨2,3,.positive⟩,
  ⟨1,6,.positive⟩, ⟨3,5,.positive⟩, ⟨1,6,.positive⟩, ⟨0,2,.negative⟩, ⟨2,3,.negative⟩, ⟨4,5,.negative⟩] [.trim 0,
  .rewrite 2 [⟨2,5,.positive⟩, ⟨2,3,.negative⟩], .rewrite 7 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1
  [⟨1,5,.positive⟩, ⟨1,2,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, p 5, m 4, m 3, m 2, m 1, p 2, p 5, m 4, m 3], .band false [p 3, p 4, p 3, p 2, m 3,
  m 4, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, m 4, m 5, p 4, p 3, p 2, m 3, p 5, p 4, p 3, p 2, p 1, p 0, m
  1, m 2, m 3, m 4, m 5, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 1, p 0, m 1, p 3, p 2, m 3]
  [⟨2,4,.negative⟩, ⟨2,5,.negative⟩, ⟨0,1,.negative⟩, ⟨1,3,.negative⟩, ⟨3,5,.negative⟩, ⟨5,6,.positive⟩,
  ⟨2,3,.positive⟩, ⟨5,6,.positive⟩, ⟨3,4,.positive⟩, ⟨3,6,.positive⟩] [.trim 0, .trim 0, .rewrite 1
  [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 4 [⟨2,4,.positive⟩,
  ⟨1,2,.positive⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.positive⟩], .rewrite 7 [⟨0,4,.negative⟩, ⟨2,4,.positive⟩],
  .trim 2, .turn 2 0]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, p 5, m 4, m 3, m 2, p 1, m 2, p 5, m 4, p 3], .band false [m 2, m 0, m 0]
  [⟨4,6,.negative⟩, ⟨3,4,.negative⟩, ⟨1,3,.negative⟩, ⟨4,6,.negative⟩, ⟨4,5,.positive⟩, ⟨1,2,.positive⟩,
  ⟨0,1,.positive⟩, ⟨5,6,.positive⟩, ⟨1,2,.positive⟩, ⟨2,4,.positive⟩] [.trim 0, .rewrite 6 [⟨4,5,.positive⟩,
  ⟨3,5,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,5,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩, ⟨3,4,.negative⟩],
  .rewrite 6 [⟨4,5,.positive⟩, ⟨0,2,.negative⟩], .rewrite 8 [⟨4,5,.positive⟩, ⟨2,3,.negative⟩], .rewrite 8
  [⟨4,5,.positive⟩, ⟨3,4,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, p 5, m 4, m 3, p 2, p 1, m 2, p 5, m 4, m 3], .band false [p 3, p 2, p 1, m 2, m 3]
  [⟨4,6,.negative⟩, ⟨1,4,.negative⟩, ⟨1,3,.negative⟩, ⟨3,5,.negative⟩, ⟨4,5,.positive⟩, ⟨2,6,.positive⟩,
  ⟨0,2,.positive⟩, ⟨5,6,.positive⟩, ⟨0,2,.positive⟩, ⟨0,1,.positive⟩] [.rewrite 1 [⟨1,3,.negative⟩,
  ⟨3,4,.negative⟩], .rewrite 2 [⟨4,5,.positive⟩, ⟨3,4,.negative⟩], .rewrite 2 [⟨0,2,.positive⟩, ⟨0,6,.positive⟩],
  .rewrite 6 [⟨3,4,.negative⟩, ⟨1,4,.negative⟩], .rewrite 8 [⟨4,6,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1
  [⟨3,4,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩, ⟨0,4,.positive⟩], .trim 1, .rewrite 6
  [⟨3,5,.negative⟩, ⟨0,1,.positive⟩], .rewrite 8 [⟨3,5,.negative⟩, ⟨3,4,.positive⟩], .rewrite 8 [⟨0,3,.negative⟩,
  ⟨0,5,.positive⟩], .trim 5, .turn 3 0]⟩,
  ⟨[p 0, p 0, p 2, m 1, p 0, p 5, m 4, p 3, m 2, p 1, m 2, p 5, m 4, m 3], .band false [p 3, p 4, p 3, p 2, m 3,
  m 4, p 5, p 4, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 5, p 0, p 3, p 2, p 1, m 2, m 3] [⟨1,5,.negative⟩,
  ⟨0,2,.negative⟩, ⟨2,4,.negative⟩, ⟨5,6,.positive⟩, ⟨4,5,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩,
  ⟨3,4,.positive⟩] [.trim 6, .rewrite 5 [⟨0,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨4,5,.positive⟩,
  ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .trim 2, .rewrite 4 [⟨0,4,.positive⟩,
  ⟨0,3,.negative⟩], .rewrite 5 [⟨0,1,.positive⟩, ⟨1,4,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 2, p 1, m 0, p 5, m 4, m 3, p 2, m 1, m 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, p 1, m 0, p 5, m 4, p 3, m 2, m 1, m 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, p 1, m 0, p 5, m 4, p 3, p 2, m 1, m 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, p 1, p 0, p 5, m 4, m 3, m 2, m 1, m 2, p 5, m 4, p 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, p 1, p 0, p 5, m 4, m 3, p 2, m 1, m 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩,
  ⟨[p 0, p 0, p 2, p 1, p 0, p 5, m 4, p 3, m 2, m 1, m 2, p 5, m 4, m 3], .artin [.fixed 6 [.cycle 8, .braid 0 0
  0], .fixed 6 [.cycle 9, .braid 0 0 3], .fixed 6 [.cycle 12, .cancel 0 1]]⟩
]

private def codes : List Nat := [
  2352189450261327, 2352188634530606, 2655064494105063, 2655063678374342, 2373546916454065,
  2676421207315597, 2676421960297801, 2352051591740917, 2654925882602449, 2352178030002672,
  2654926635584653, 2655053073846408, 2676422023017757, 2373557520951241, 2676431811812773,
  2373683959212996, 2676432564794977, 2676559003056732, 2352188634499848, 2655063678343584,
  2676432627514933, 2676559065776688, 2373557520953269, 2373556705222548, 2373683959215024,
  2676432564797005, 2373684712197228, 2676431749066284, 2676559003058760, 2352188634501876,
  2352189387484080, 2655063678345612, 2676432627516961, 2373684774917184, 2676559065778716,
  2676559818760920, 2373694563712200, 2373695316694404, 2676569607555936, 2373695379414360,
  2676569670275892, 2676570423258096
]

def checkBatch (i : Nat) : Bool :=
  checkSevenExactBatch first 9 suffixes codes i

def checkReplay (i : Nat) : Bool := replays[i]?.any SevenShortening.check

theorem checkBatch_eq : checkBatch =
    checkSevenExactBatch first 9 suffixes (sevenShorteningCodes replays []) := by
  have codeMatches : codes = sevenShorteningCodes replays [] := by decide +kernel
  funext i
  change checkSevenExactBatch first 9 suffixes codes i = _
  rw [codeMatches]

theorem suffixes_eq : sevenSigningSuffixes first 9 = suffixes := by decide +kernel

theorem suffixes_length : suffixes.length = 16 := by decide +kernel

theorem replays_length : replays.length = 42 := by decide +kernel

end Jones.FourteenCrossing.Seven323222.First
