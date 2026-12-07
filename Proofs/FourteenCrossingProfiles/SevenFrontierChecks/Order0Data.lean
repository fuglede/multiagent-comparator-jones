import Proofs.FourteenCrossingSevenPackedBatches

namespace Jones.FourteenCrossing.SevenFrontier.Order0

open ThirteenCrossing

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 4, 3, 5, 4, 5]

def replays : List SevenShortening := [
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, m 1, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, p 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 1, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, m 1, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, p 1, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, m 1, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 2, p 1, p 3, m 2, p 1, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 2, p 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, m 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, m 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, m 0, p 2, p 1, p 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 2, p 1, p 4, p 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 8, .braid 0 5 5], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6
    [.cycle 2, .exposeCycle 6], .fixed 6 [.cycle 5, .braid 0 0 4], .fixed 6 [.cycle 10, .braid 3 3 3], .fixed 6
    [.cycle 13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .fixed 6 [.cycle 4, .braid 0 0 6], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, p 1, p 4, m 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 8, .braid 0 5 5], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6
    [.cycle 2, .exposeCycle 6], .fixed 6 [.cycle 5, .braid 0 0 4], .fixed 6 [.cycle 10, .braid 3 3 3], .fixed 6
    [.cycle 13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 3, p 2, m 1, p 4, p 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .fixed 6 [.cycle 4, .braid 0 0 6], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, p 3, p 2, m 1, p 4, m 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 12, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 6], .fixed 6 [.cycle 13, .braid 0 0 0], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 3, m 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 8, .braid 0 5 5], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6
    [.cycle 2, .exposeCycle 6], .fixed 6 [.cycle 5, .braid 0 0 4], .fixed 6 [.cycle 10, .braid 3 3 3], .fixed 6
    [.cycle 13, .braid 0 0 0], .trim 1 true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, p 3, m 2, m 1, p 4, p 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .flype 3 2 9 true, .fixed 6 [.cycle 4, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0
    0 4], .fixed 6 [.cycle 11, .exposeCycle 7], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 7, .exposeCycle
    7], .fixed 6 [.cycle 4, .exposeCycle 3], .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle
    2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 1, .braid 0 0 1], .trim 1 false]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 1, p 4, p 3, m 5, p 4, m 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .flype 3 2 9 true, .fixed 6 [.cycle 4, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0
    0 4], .fixed 6 [.cycle 11, .exposeCycle 7], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 7, .exposeCycle
    7], .fixed 6 [.cycle 4, .exposeCycle 3], .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle
    2], .fixed 6 [.cycle 0, .braid 1 1 1], .fixed 6 [.cycle 1, .braid 0 0 1], .trim 1 false]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .fixed 6 [.cycle 4, .braid 0 0 6], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1
    true]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, p 3, m 2, m 1, p 4, m 3, m 5, p 4, m 5], .reverse (.band false [] [⟨5,6,.negative⟩,
    ⟨4,5,.positive⟩, ⟨5,6,.negative⟩, ⟨3,4,.negative⟩, ⟨4,5,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,2,.positive⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩] [.rewrite 5 [⟨1,3,.negative⟩,⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,⟨1,2,.negative⟩],
    .rewrite 1 [], .rewrite 0 [⟨0,1,.positive⟩,⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩,⟨2,3,.positive⟩],
    .trim 2])⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 2, p 1, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .fixed 6 [.cycle 4, .braid 0 0 6], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 3, m 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 0, .exposeCycle 3], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6
    [.cycle 10, .braid 0 0 2], .fixed 6 [.cycle 4, .braid 0 0 6], .fixed 6 [.cycle 12, .braid 1 1 1], .trim 1
    true]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, m 3, m 2, p 1, p 4, p 3, m 5, p 4, m 5], .band false [] [⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨4,5,.positive⟩, ⟨3,4,.positive⟩, ⟨5,6,.negative⟩, ⟨4,5,.positive⟩,
    ⟨5,6,.negative⟩] [.flype 0 2 3 0, .rewrite 0 [⟨0,2,.positive⟩,⟨0,1,.negative⟩], .rewrite 1 [], .rewrite 1
    [⟨1,2,.positive⟩,⟨1,3,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,⟨1,4,.negative⟩], .rewrite 2
    [⟨1,2,.positive⟩,⟨1,3,.negative⟩], .rewrite 2 [⟨3,4,.positive⟩,⟨3,5,.positive⟩], .rewrite 9
    [⟨2,4,.positive⟩,⟨1,4,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩,⟨3,4,.negative⟩], .rewrite 1 [], .rewrite 2
    [⟨5,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩,⟨4,6,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,⟨4,6,.positive⟩], .rewrite 1
    [⟨3,6,.negative⟩,⟨4,6,.positive⟩], .rewrite 1 [⟨2,4,.positive⟩,⟨2,6,.positive⟩], .trim 4, .rewrite 2
    [⟨4,5,.negative⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨0,2,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,⟨3,5,.positive⟩], .rewrite 1
    [⟨1,2,.positive⟩,⟨3,5,.positive⟩], .rewrite 1 [], .rewrite 1 [⟨4,5,.negative⟩,⟨1,3,.negative⟩], .rewrite 1
    [⟨1,4,.negative⟩,⟨1,3,.negative⟩], .trim 3]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, m 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 1, p 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, p 3, m 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, p 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, m 3, m 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, p 3, m 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.flype 0 2 3 true, .fixed 6
    [.cycle 0, .braid 0 0 0], .fixed 6 [.cycle 8, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, m 2, p 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 8, .braid 5 5 5], .trim 1 true]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, m 3, p 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, m 1, p 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, p 1, m 3, m 2, m 1, p 4, p 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, m 2, p 1, p 3, m 2, m 1, p 4, m 3, m 5, p 4, m 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, m 3, m 2, m 1, m 4, p 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, m 1, p 3, m 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩,
  ⟨[p 0, p 0, p 1, p 0, p 2, p 1, m 3, m 2, m 1, m 4, m 3, p 5, m 4, p 5], .artin [.fixed 6 [.cycle 1, .braid 0 0 0],
    .fixed 6 [.cycle 7, .braid 0 5 5], .fixed 6 [.cycle 2, .cancel 0 5]]⟩
]

def pending : List (BraidWord 6) := [
  [p 0, p 0, m 1, p 0, m 2, m 1, p 3, p 2, m 1, p 4, p 3, m 5, p 4, m 5],
  [p 0, p 0, p 1, m 0, m 2, p 1, p 3, m 2, p 1, p 4, m 3, m 5, p 4, m 5]
]

def codes : List Nat := sevenShorteningCodes replays pending

private def masks : List Nat :=
  [4608, 4612, 4616, 4620, 4624, 4628, 4632, 4636, 4640, 4644, 4648, 4652, 4656, 4660, 4664, 4668, 4672,
   4676, 4680, 4684, 4688, 4692, 4696, 4700, 4704, 4708, 4712, 4716, 4720, 4724, 4728, 4736, 4740, 4744,
   4748, 4752, 4756, 4760, 4764, 4768, 4772, 4776, 4780, 4784, 4788, 4792, 4796, 4800, 4804, 4808, 4812,
   4816, 4820, 4824, 4828, 4832, 4836, 4840, 4848, 4852, 4860, 4864, 4868, 4872, 4876, 4880, 4884, 4888,
   4892, 4896, 4900, 4904, 4908, 4912, 4916, 4924, 4928, 4932, 4936, 4944, 4948, 4956, 4960, 4964, 4980,
   4984, 4988, 4992, 4996, 5000, 5004, 5008, 5012, 5016, 5020, 5024, 5028, 5036, 5040, 5044, 5048, 5052,
   5056, 5060, 5068, 5072, 5076, 5080, 5084, 5092, 5096, 5100, 5104, 5108, 5112, 5116, 5632, 5636, 5640,
   5644, 5648, 5652, 5656, 5660, 5664, 5668, 5672, 5676, 5680, 5684, 5688, 5696, 5700, 5704, 5708, 5712,
   5716, 5720, 5728, 5732, 5736, 5740, 5744, 5752, 5756, 5760, 5764, 5768, 5772, 5776, 5780, 5784, 5788,
   5792, 5796, 5800, 5808, 5812, 5820, 5824, 5828, 5832, 5840, 5844, 5848, 5852, 5856, 5864, 5868, 5876,
   5880, 5884, 5888, 5892, 5896, 5904, 5908, 5916, 5920, 5924, 5940, 5944, 5948, 5952, 5960, 5964, 5972,
   5976, 5980, 5984, 5988, 5992, 5996, 6000, 6004, 6008, 6012, 6016, 6020, 6028, 6032, 6036, 6040, 6044,
   6052, 6056, 6060, 6064, 6068, 6072, 6076, 6084, 6088, 6092, 6096, 6100, 6104, 6108, 6112, 6116, 6120,
   6124, 6128, 6132, 6136, 6140, 10240, 10244, 10248, 10252, 10256, 10260, 10264, 10268, 10272, 10276,
   10280, 10284, 10288, 10292, 10296, 10300, 10304, 10308, 10312, 10316, 10320, 10324, 10328, 10332,
   10336, 10340, 10344, 10348, 10352, 10356, 10360, 10364, 10368, 10372, 10376, 10380, 10384, 10388,
   10392, 10396, 10400, 10404, 10408, 10412, 10416, 10420, 10424, 10428, 10432, 10436, 10440, 10444,
   10448, 10452, 10464, 10468, 10472, 10476, 10480, 10488, 10492, 10496, 10500, 10504, 10508, 10512,
   10516, 10520, 10524, 10528, 10532, 10536, 10540, 10544, 10552, 10556, 10560, 10564, 10568, 10572,
   10576, 10584, 10588, 10592, 10596, 10600, 10604, 10608, 10612, 10616, 10620, 10624, 10628, 10632,
   10636, 10640, 10644, 10648, 10652, 10656, 10664, 10668, 10672, 10676, 10680, 10684, 10688, 10696,
   10700, 10708, 10712, 10720, 10724, 10728, 10732, 10736, 10740, 10744, 11264, 11268, 11272, 11276,
   11280, 11284, 11288, 11292, 11296, 11300, 11304, 11308, 11312, 11316, 11320, 11324, 11328, 11332,
   11336, 11340, 11344, 11348, 11352, 11356, 11360, 11364, 11368, 11372, 11376, 11380, 11384, 11388,
   11392, 11396, 11400, 11404, 11408, 11412, 11424, 11428, 11432, 11436, 11440, 11448, 11452, 11456,
   11460, 11464, 11468, 11472, 11476, 11480, 11484, 11488, 11492, 11496, 11500, 11504, 11508, 11512,
   11516, 11520, 11524, 11528, 11532, 11536, 11544, 11548, 11552, 11556, 11560, 11564, 11568, 11572,
   11576, 11580, 11584, 11588, 11592, 11596, 11600, 11604, 11608, 11612, 11616, 11620, 11624, 11628,
   11632, 11636, 11640, 11644, 11648, 11656, 11660, 11668, 11672, 11680, 11684, 11688, 11692, 11696,
   11700, 11704, 11712, 11716, 11720, 11724, 11728, 11732, 11736, 11740, 11744, 11748, 11752, 11756,
   11760, 11764, 11768, 11772]

def declared : List (BraidWord 6) := sevenSigningsFromMasks order masks

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkedReplays : replays.all SevenShortening.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier.Order0
