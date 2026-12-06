import Proofs.FourteenCrossingFiveBandReplay

/-! Band replays for signings of the `[3,3,6,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3362 : List Case := [
  ⟨[p 0, p 0, p 1, m 2, m 2, p 3, m 2, m 2, m 1, p 0, m 1, m 2, p 3, p 2], [p 3, p 3, p 2, m 3],
    [⟨2,4,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨0,2,.positive⟩, ⟨0,4,.positive⟩, ⟨1,3,.negative⟩, ⟨1,4,.positive⟩, ⟨2,3,.positive⟩,
    ⟨0,2,.negative⟩, ⟨1,2,.negative⟩], [.rewrite 5 [⟨2,4,.positive⟩, ⟨0,2,.positive⟩], .stabilize 0
    .negative, .rewrite 3 [⟨1,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 8 [⟨3,4,.positive⟩,
    ⟨1,2,.positive⟩], .rewrite 12 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 12 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 12 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 12 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 12 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩,
    ⟨2,4,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩,
    ⟨1,4,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .trim 5, .rewrite 10
    [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 2
    [⟨2,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 10
    [⟨1,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 4
    [⟨1,3,.positive⟩, ⟨1,4,.positive⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨0,4,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨0,4,.positive⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .rewrite 1
    [⟨1,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 11 [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 2
    [⟨2,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨0,1,.positive⟩], .rewrite 10
    [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨2,3,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 2, m 2, p 3, m 2, m 2, m 1, p 0, m 1, p 2, p 3, m 2], [p 2, p 3], [⟨3,4,.negative⟩,
    ⟨1,3,.negative⟩, ⟨0,1,.negative⟩, ⟨0,3,.negative⟩, ⟨0,4,.positive⟩, ⟨1,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨1,2,.positive⟩, ⟨1,4,.positive⟩, ⟨2,3,.positive⟩, ⟨0,2,.negative⟩,
    ⟨1,2,.negative⟩], [.rewrite 3 [⟨0,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 11 [⟨0,4,.positive⟩,
    ⟨1,4,.negative⟩], .rewrite 5 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .rewrite 2 [⟨0,3,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨3,4,.negative⟩,
    ⟨2,4,.positive⟩], .rewrite 11 [⟨3,4,.negative⟩, ⟨0,4,.negative⟩], .turn 0 5, .rewrite 0
    [⟨0,1,.negative⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨0,3,.negative⟩, ⟨0,4,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .turn 0 10, .rewrite 3 [⟨0,3,.positive⟩,
    ⟨0,4,.positive⟩], .turn 0 9, .rewrite 4 [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .turn 0 8, .rewrite 5
    [⟨1,2,.positive⟩, ⟨0,4,.positive⟩], .turn 0 7, .rewrite 6 [⟨0,3,.negative⟩, ⟨0,4,.positive⟩], .turn
    0 6, .rewrite 7 [], .trim 4, .rewrite 6 [⟨1,2,.positive⟩, ⟨0,1,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 1, m 2, m 2, m 2, m 2, m 1, p 0, m 1, p 3, m 2, p 3, p 2], [p 3, p 3, p 2, m 3],
    [⟨2,4,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨0,2,.negative⟩, ⟨0,2,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩, ⟨0,2,.positive⟩], [.stabilize 0 .negative, .rewrite 10 [⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 7 [⟨3,4,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨3,4,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 12 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 12 [⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩], .trim 5, .rewrite 3 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 5 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 11
    [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11
    [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 2, m 2, m 2, m 2, m 1, p 0, m 1, p 2, p 3, m 2, p 3], [p 2, p 3, p 3],
    [⟨3,4,.negative⟩, ⟨1,3,.negative⟩, ⟨0,2,.negative⟩, ⟨0,3,.negative⟩, ⟨0,3,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩, ⟨2,3,.positive⟩, ⟨1,4,.negative⟩,
    ⟨2,4,.positive⟩, ⟨0,2,.positive⟩], [.rewrite 9 [⟨2,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11
    [⟨3,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 0 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 11, .rewrite 2 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn
    0 10, .rewrite 3 [], .trim 4, .turn 3 0, .stabilize 0 .positive, .turn 0 8, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .turn 0 9,
    .rewrite 2 [], .trim 0]⟩,
  ⟨[p 0, p 0, m 1, m 2, m 2, p 1, p 0, m 3, p 2, m 1, p 2, p 2, m 3, m 2], [p 3, p 1, p 0, m 1, p 3, p
    2, m 3, p 1, p 0, m 1, p 2, p 3, p 2, p 1, m 2, m 3, p 0, p 3, p 2, p 1, p 0, m 1, m 2, p 3, p 2, p
    1, p 0, m 1, m 2, m 3, p 2, p 1, p 0, m 1, m 2, p 3, p 3], [⟨0,1,.negative⟩, ⟨1,2,.positive⟩,
    ⟨1,2,.positive⟩, ⟨2,4,.positive⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩], []⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 3, m 2, p 1, p 3, m 2, m 2, m 2, m 2, m 1], [p 3, p 2, p 3],
    [⟨1,4,.negative⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩, ⟨1,4,.positive⟩, ⟨3,4,.positive⟩,
    ⟨0,2,.negative⟩, ⟨1,3,.negative⟩, ⟨1,3,.negative⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,3,.positive⟩], [.rewrite 3 [⟨1,3,.positive⟩, ⟨1,4,.positive⟩], .rewrite 4
    [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 7 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 4
    [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 4 [⟨0,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 11
    [⟨1,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 6 [⟨1,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 8
    [⟨2,4,.negative⟩, ⟨1,2,.positive⟩], .rewrite 3 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .flype 0 1 9 4,
    .turn 0 9, .rewrite 0 [⟨1,4,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩,
    ⟨2,4,.positive⟩], .turn 0 11, .rewrite 2 [], .trim 4]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 3, m 2, p 1, m 2, m 2, p 3, m 2, m 2, m 1], [p 3, p 2, p 3],
    [⟨1,4,.negative⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩, ⟨1,4,.positive⟩, ⟨3,4,.positive⟩,
    ⟨0,2,.negative⟩, ⟨0,3,.negative⟩, ⟨0,3,.negative⟩, ⟨2,3,.positive⟩, ⟨0,1,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,3,.positive⟩], [.rewrite 3 [⟨1,3,.positive⟩, ⟨1,4,.positive⟩], .rewrite 4
    [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite 7 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 4
    [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite 2 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 10 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 8
    [⟨1,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 11 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .rewrite 11
    [⟨2,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨2,4,.positive⟩, ⟨1,2,.negative⟩], .trim 4, .turn 0
    8, .rewrite 0 [⟨0,2,.negative⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨1,2,.positive⟩],
    .turn 0 10, .rewrite 2 [], .rewrite 8 [⟨0,1,.negative⟩, ⟨1,3,.positive⟩], .rewrite 8
    [⟨0,1,.negative⟩, ⟨1,2,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 2, m 1, m 3, m 2, m 2, p 1, m 2, p 3, p 2], [p 3, p 1, p 3, p 2, m 3],
    [⟨2,4,.negative⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩, ⟨2,4,.positive⟩,
    ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨2,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,4,.positive⟩], [.rewrite 4
    [⟨0,4,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨0,4,.positive⟩, ⟨2,4,.positive⟩], .rewrite 4
    [⟨1,2,.negative⟩, ⟨1,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨2,4,.positive⟩], .rewrite 3
    [⟨0,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .flype 3 2 3 1,
    .rewrite 0 [⟨1,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨1,4,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 9 [⟨1,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 5 [⟨0,4,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 9 [⟨0,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 9 [⟨0,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 9 [⟨0,3,.positive⟩, ⟨3,4,.negative⟩], .trim
    4, .turn 3 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 2, m 1, p 3, m 2, m 2, p 1, m 2, m 3, p 2], [p 3, p 2, p 1, m 2, m 3, p
    1, p 0, p 1, p 0, m 1, p 3, p 2, m 3, p 1, p 3, p 2, m 3, p 2, p 2], [⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,3,.positive⟩, ⟨0,3,.positive⟩], []⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, m 2, m 2, p 3, m 2, m 2, p 1, m 2, p 3, p 2], [p 3, p 1, p 0, p 2, p 1, m
    2, p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3, p 3, p 2, m 3], [⟨2,4,.negative⟩, ⟨2,4,.negative⟩,
    ⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨1,4,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,4,.negative⟩, ⟨3,4,.negative⟩, ⟨1,3,.positive⟩, ⟨0,1,.positive⟩], [.turn 0 11,
    .rewrite 0 [⟨2,4,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨0,1,.positive⟩], .turn
    0 11, .rewrite 2 [⟨2,4,.negative⟩, ⟨0,1,.positive⟩], .turn 0 10, .rewrite 3 [], .trim 0, .turn 0 7,
    .rewrite 0 [⟨1,2,.positive⟩, ⟨0,3,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,3,.positive⟩], .turn
    0 8, .rewrite 2 [], .trim 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3362_checked : cases3362.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
