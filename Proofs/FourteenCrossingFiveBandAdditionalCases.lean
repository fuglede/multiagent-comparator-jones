import Proofs.FourteenCrossingFiveBandReplay

/-! Band replays for the `[4,5,2,3]`, `[2,7,3,2]`, and `[3,2,7,2]` profiles. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def additionalCases : List Case := [
  ⟨[p 0, p 0, m 1, m 1, p 0, m 1, p 0, p 2, m 1, p 3, m 2, m 1, p 3, p 3], [p 3], [⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨0,2,.negative⟩, ⟨1,2,.positive⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩,
    ⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨0,4,.positive⟩, ⟨3,4,.positive⟩,
    ⟨3,4,.positive⟩], [.turn 0 11, .rewrite 0 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .turn 0 11, .rewrite 2 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 10, .rewrite 3 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 4 [⟨0,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 5 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 6
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite 7 [], .rewrite 1 [⟨0,3,.positive⟩,
    ⟨0,4,.positive⟩], .rewrite 4 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 7 [⟨0,2,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 9 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 2 [⟨0,2,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 9 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 5 [⟨2,3,.positive⟩,
    ⟨1,4,.negative⟩], .rewrite 2 [⟨0,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 9 [⟨0,1,.positive⟩,
    ⟨1,4,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,3,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 2, p 1, m 0, m 3, m 3, p 2, p 1, p 1, m 3], [p 3, p 2, m 3, p 0, p 3, p
    2, m 3, p 1, p 3, p 2, m 3, p 1], [⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨2,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨2,4,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩], [.trim 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 2, p 1, m 0, m 3, p 2, p 1, p 1, m 3, m 3], [p 3, p 0, p 3, p 2, p 1, m
    2, p 3, p 2, m 3, p 1], [⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨2,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨2,4,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩], [.rewrite 2 [⟨3,4,.positive⟩,
    ⟨2,4,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 4 [⟨1,2,.negative⟩,
    ⟨0,3,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨1,3,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 1, m 1, p 0, m 1, p 2, m 1, p 3, p 3, m 2, p 3], [], [⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩,
    ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13, .rewrite 2
    [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 11, .rewrite 4 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 5 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7
    [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 8 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 6, .rewrite 9 [], .rewrite 11 [⟨2,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨1,4,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩,
    ⟨2,3,.negative⟩], .rewrite 4 [⟨0,1,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 8 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨0,1,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 1, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 3, p 3], [], [⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩,
    ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13, .rewrite 2
    [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 11, .rewrite 4 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 5 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7
    [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 8 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 6, .rewrite 9 [], .stabilize 2 .negative, .rewrite 10 [⟨2,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite
    1 [⟨3,4,.positive⟩, ⟨1,3,.negative⟩], .trim 5, .rewrite 0 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩],
    .rewrite 11 [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .rewrite 5 [⟨0,1,.positive⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 8 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 9 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 3 [⟨0,1,.negative⟩, ⟨2,3,.negative⟩], .turn 0 10, .rewrite 0 [⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨2,3,.positive⟩], .turn 0 11, .rewrite 2 [], .trim
    4]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, p 2, m 1, p 3, p 3, m 2, m 1, m 1, p 3], [p 1, p 3, p 2, p 1, p 0, m
    1, m 2, m 3, p 0, p 0, p 2, p 1, m 2, p 1, p 2, p 3, p 3], [⟨0,4,.positive⟩, ⟨0,2,.positive⟩,
    ⟨0,2,.positive⟩, ⟨1,3,.positive⟩, ⟨0,2,.negative⟩, ⟨3,4,.negative⟩], [.trim 1]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, m 2, p 1, m 3, m 3, p 2, p 1, p 1, m 3], [m 1, p 3, p 2, p 1, m 0, m
    1, m 2, m 3, m 3, m 0, m 1], [⟨1,2,.positive⟩, ⟨2,4,.positive⟩, ⟨1,4,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,3,.negative⟩, ⟨1,3,.positive⟩], [.trim 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, p 2, m 1, p 3, m 2, m 1, m 1, p 3, p 3], [p 3, p 2, p 1, m 2, m 3, p
    1, p 0, p 2, p 0, p 1, p 2, p 3, p 3, p 3], [⟨1,3,.negative⟩, ⟨2,4,.positive⟩, ⟨1,2,.positive⟩,
    ⟨0,2,.positive⟩], []⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, m 2, p 1, m 3, p 2, p 1, p 1, m 3, m 3], [m 1, m 3, m 3, m 1, m 3, m
    0, m 1], [⟨0,2,.positive⟩, ⟨0,1,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.positive⟩, ⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩], [.trim 4]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, p 1, m 2, p 1, m 3, m 3, p 2, p 1, m 3], [p 3, p 2, p 1, m 0, m 1, m
    2, m 3, m 0, m 3, m 0], [⟨0,4,.negative⟩, ⟨1,2,.positive⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩,
    ⟨0,1,.positive⟩, ⟨1,3,.positive⟩, ⟨0,1,.negative⟩, ⟨2,4,.negative⟩], [.trim 3, .rewrite 6 []]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, p 1, m 2, p 1, m 3, p 2, p 1, m 3, m 3], [m 3, m 0, m 3, m 0],
    [⟨3,4,.negative⟩, ⟨1,2,.positive⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨1,3,.positive⟩, ⟨0,2,.negative⟩, ⟨2,4,.negative⟩], [.rewrite 0 [⟨1,2,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 6 [⟨0,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 1 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 3 [⟨0,4,.negative⟩, ⟨1,3,.positive⟩],
    .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.positive⟩], .rewrite 7 [⟨3,4,.negative⟩, ⟨1,4,.positive⟩], .turn
    2 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, p 1, p 1, m 2, p 1, m 3, m 3, p 2, m 3], [m 0, m 3, m 0],
    [⟨1,2,.positive⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩,
    ⟨0,4,.positive⟩, ⟨0,1,.positive⟩, ⟨1,3,.positive⟩, ⟨0,2,.negative⟩, ⟨2,4,.negative⟩], [.rewrite 3
    [⟨1,4,.negative⟩, ⟨1,3,.negative⟩], .rewrite 5 [⟨0,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 2 [⟨3,4,.negative⟩, ⟨1,4,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,4,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,4,.negative⟩], .rewrite 1
    [⟨1,3,.positive⟩, ⟨0,4,.negative⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 1
    [⟨0,4,.negative⟩, ⟨0,1,.negative⟩], .trim 3, .turn 1 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 1, m 0, p 1, p 1, m 2, p 1, m 3, p 2, m 3, m 3], [p 2, p 3, p 2, p 1, p 0, m
    1, m 2, m 3, p 2, p 3, p 3, p 2, p 1, m 2, m 3, p 2, p 1, m 2, p 3, p 2, m 3], [⟨0,1,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨2,4,.negative⟩, ⟨3,4,.positive⟩, ⟨2,4,.positive⟩, ⟨2,4,.positive⟩], [.stabilize 0 .negative,
    .rewrite 7 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 2 [⟨0,1,.negative⟩, ⟨4,5,.negative⟩],
    .rewrite 5 [⟨1,2,.negative⟩, ⟨0,3,.positive⟩], .rewrite 5 [⟨0,1,.negative⟩, ⟨3,4,.negative⟩],
    .rewrite 10 [⟨0,1,.negative⟩, ⟨2,3,.positive⟩], .rewrite 10 [⟨0,1,.negative⟩, ⟨2,4,.positive⟩],
    .rewrite 10 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .rewrite 10 [⟨0,1,.negative⟩, ⟨1,3,.positive⟩],
    .trim 5, .rewrite 0 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .trim 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 2, m 1, p 0, m 1, m 1, m 1, p 3, p 3, m 2, p 3], [p 2, p 3, p 3],
    [⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨0,1,.negative⟩, ⟨1,4,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,4,.positive⟩, ⟨2,3,.positive⟩, ⟨0,2,.negative⟩, ⟨0,2,.negative⟩, ⟨0,4,.negative⟩,
    ⟨2,4,.positive⟩, ⟨1,2,.positive⟩, ⟨2,3,.positive⟩, ⟨0,4,.positive⟩], [.turn 1 0, .stabilize 0
    .positive, .rewrite 1 [⟨0,2,.negative⟩, ⟨2,4,.negative⟩], .rewrite 2 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 8 [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .rewrite 3 [⟨4,5,.positive⟩,
    ⟨0,1,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨0,1,.positive⟩], .rewrite 4 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 5 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 14 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 14 [⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 3 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 14 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨2,4,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 9 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 14 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 14 [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 14 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 13 [⟨2,3,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨2,3,.positive⟩], .trim 5, .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 13
    [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 13 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 13
    [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 13 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 13
    [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 13 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 12
    [⟨2,3,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 9
    [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 2 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 13
    [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 2 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 13
    [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 2, m 1, p 0, m 1, m 1, m 1, p 3, m 2, p 3, p 3], [p 2, p 1, p 0, p 3, p 2, m
    3, p 1, p 2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3, p 3, p 3], [⟨3,4,.negative⟩, ⟨1,2,.negative⟩,
    ⟨3,4,.negative⟩, ⟨1,4,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.positive⟩,
    ⟨1,4,.negative⟩, ⟨1,4,.negative⟩], [.turn 2 0, .stabilize 0 .positive, .rewrite 4 [⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .trim 5, .turn 0 11, .rewrite 0 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13, .rewrite 2 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 12, .rewrite 3 [], .rewrite 0 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩,
    ⟨1,4,.negative⟩], .rewrite 11 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 10 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .trim 2, .rewrite 3
    [⟨0,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 9
    [⟨0,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 9
    [⟨0,1,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 9
    [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .turn 2 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 3, m 2, p 1, p 1, p 3, p 2, m 1, m 1, m 1, m 2], [p 3, p 1, p 0, p 2, p 1, p
    3, p 2, p 1, p 0, m 1, m 2, m 3, p 3], [⟨2,4,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨1,4,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.negative⟩, ⟨1,4,.negative⟩, ⟨2,4,.negative⟩], [.trim 0,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, p 1, p 1, p 3, p 2, m 1, m 1, m 1, m 2, p 3], [m 3, p 1, m 0, m 1, m 3, p
    1, m 0, m 1, m 0, p 2, m 1, m 2, m 0, p 2, m 1, m 2, m 3], [⟨1,3,.negative⟩, ⟨1,3,.negative⟩,
    ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.positive⟩, ⟨2,4,.negative⟩,
    ⟨0,3,.negative⟩], [.trim 4, .rewrite 2 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 1, p 1, p 3, m 2, m 1, m 1, p 3, m 2], [p 2, p 3], [⟨1,3,.negative⟩,
    ⟨0,1,.negative⟩, ⟨0,1,.negative⟩, ⟨1,3,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.positive⟩,
    ⟨1,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩], [.rewrite 9 [⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 0 [⟨1,4,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 9, .rewrite 2 [], .trim 4,
    .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 3, m 2, m 2, m 2, p 3, m 2, m 2, p 1, m 2], [p 2, p 3, p 2, p 1, m 2, m
    3, p 3], [⟨1,3,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨0,3,.positive⟩, ⟨0,3,.positive⟩, ⟨2,4,.positive⟩, ⟨0,1,.positive⟩], [.rewrite 9
    [⟨1,3,.negative⟩, ⟨0,3,.positive⟩], .trim 1, .rewrite 5 [⟨0,2,.positive⟩, ⟨0,3,.positive⟩], .rewrite
    8 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .turn 1 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem additionalCases_checked : additionalCases.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
