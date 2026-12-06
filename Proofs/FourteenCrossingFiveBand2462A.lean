import Proofs.FourteenCrossingFiveBandReplay

/-! Band replays for signings of the `[2,4,6,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases2462A : List Case := [
  ⟨[p 0, m 1, p 0, m 1, m 2, m 2, m 3, p 2, m 1, p 2, p 2, p 1, m 3, p 2], [p 2, p 3, p 2, p 1, m 2, m
    3, p 3, p 2, p 1, m 2, m 3], [⟨1,3,.negative⟩, ⟨0,1,.negative⟩, ⟨0,2,.negative⟩, ⟨0,2,.negative⟩,
    ⟨2,4,.negative⟩, ⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨2,4,.positive⟩,
    ⟨0,2,.positive⟩], [.rewrite 3 [⟨0,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 5 [⟨0,2,.positive⟩,
    ⟨0,4,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨0,4,.positive⟩], .rewrite 7 [⟨0,2,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩,
    ⟨3,4,.positive⟩], .rewrite 5 [⟨2,4,.negative⟩, ⟨0,4,.negative⟩], .rewrite 9 [⟨0,4,.negative⟩,
    ⟨0,2,.negative⟩], .rewrite 2 [⟨3,4,.positive⟩, ⟨0,4,.negative⟩], .rewrite 6 [⟨0,1,.negative⟩,
    ⟨1,4,.positive⟩], .rewrite 1 [⟨0,4,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩,
    ⟨0,1,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨0,1,.positive⟩], .rewrite 0 [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩,
    ⟨1,2,.positive⟩], .turn 0 9, .rewrite 2 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩], .turn 0 8, .rewrite 3
    [⟨0,2,.negative⟩, ⟨1,2,.positive⟩], .turn 0 7, .rewrite 4 [⟨0,4,.negative⟩, ⟨1,2,.positive⟩], .turn
    0 6, .rewrite 5 [], .rewrite 3 [⟨2,4,.negative⟩, ⟨0,4,.positive⟩], .rewrite 6 [⟨2,4,.positive⟩,
    ⟨1,4,.negative⟩], .trim 1, .turn 2 0]⟩,
  ⟨[p 0, m 1, p 0, m 2, m 2, p 1, m 3, m 2, m 2, p 1, p 1, p 2, p 3, p 2], [p 1, p 2, p 3],
    [⟨2,4,.negative⟩, ⟨0,2,.negative⟩, ⟨2,3,.negative⟩, ⟨0,4,.positive⟩, ⟨0,2,.positive⟩,
    ⟨1,3,.positive⟩, ⟨3,4,.positive⟩, ⟨1,2,.positive⟩], [.rewrite 1 [⟨2,3,.negative⟩, ⟨0,3,.negative⟩],
    .rewrite 1 [⟨0,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 6 [⟨2,3,.negative⟩, ⟨3,4,.negative⟩], .turn
    0 6, .rewrite 0 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩],
    .turn 0 7, .rewrite 2 [], .rewrite 1 [⟨0,2,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨1,3,.positive⟩, ⟨1,4,.negative⟩], .trim 3]⟩,
  ⟨[p 0, m 1, p 0, m 2, m 2, p 1, p 3, m 2, m 2, p 1, p 1, p 2, m 3, p 2], [p 3, p 2, m 3, p 2],
    [⟨0,1,.positive⟩, ⟨2,4,.positive⟩, ⟨1,3,.negative⟩, ⟨2,3,.negative⟩, ⟨2,4,.negative⟩,
    ⟨1,2,.negative⟩, ⟨0,2,.positive⟩, ⟨1,4,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩], [.rewrite 5
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨0,1,.positive⟩, ⟨2,4,.negative⟩], .rewrite 2
    [⟨1,4,.positive⟩, ⟨2,4,.negative⟩], .rewrite 9 [⟨1,2,.positive⟩, ⟨2,4,.negative⟩], .flype 1 2 5 4,
    .rewrite 0 [⟨1,4,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨2,4,.positive⟩], .turn
    0 9, .rewrite 2 [⟨0,1,.positive⟩, ⟨2,4,.positive⟩], .turn 0 8, .rewrite 3 [], .rewrite 6
    [⟨0,1,.positive⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,4,.positive⟩], .rewrite 6
    [⟨0,1,.positive⟩, ⟨0,4,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, p 2, p 2, m 1, m 3, m 2, m 2, p 1, p 1, p 2, p 3, m 2], [m 1, p 2, p 1, m 0, m 1, m
    2, p 2, m 1, m 2, p 2, p 1, m 0, m 1, m 2, m 0], [⟨3,4,.negative⟩, ⟨0,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩], [.turn 0 5,
    .rewrite 0 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn
    0 7, .rewrite 2 [], .trim 4]⟩,
  ⟨[p 0, m 1, p 0, p 2, p 2, m 1, m 3, p 2, p 2, m 1, m 1, p 2, p 3, m 2], [p 3, p 2, p 1, m 2, p 0, p
    3, p 2, m 3, p 1, p 0, m 1, p 2, p 3, p 2, p 1, m 2, m 3, p 3, p 2, p 1, m 2, m 3, p 1, p 3, p 2, m
    3, p 2, p 3], [⟨1,2,.negative⟩, ⟨1,4,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨2,4,.negative⟩], [.stabilize 0
    .negative, .rewrite 2 [⟨3,4,.positive⟩, ⟨1,3,.positive⟩], .rewrite 10 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .trim 5, .rewrite 9
    [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 9
    [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 9 [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .trim 1]⟩,
  ⟨[p 0, m 1, p 0, p 2, p 2, m 1, p 3, m 2, m 2, p 1, p 1, p 2, m 3, m 2], [p 3, p 1, p 0, p 2, p 1, p
    3, p 2, p 1, p 0, m 1, m 2, m 3, p 2, p 1, m 2, p 3], [⟨2,4,.negative⟩, ⟨3,4,.positive⟩,
    ⟨1,2,.positive⟩, ⟨2,4,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.negative⟩], [.turn 4 0]⟩,
  ⟨[p 0, m 1, p 0, p 2, p 2, m 1, p 3, p 2, p 2, m 1, m 1, p 2, m 3, m 2], [p 3, p 2, m 1, m 2, m 3, m
    1, m 3, p 3, p 2, m 1, m 2, m 3, m 2, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 0, m 3, p 1, m 0, m 1, m
    3, p 1, m 0, m 1, p 2, p 1, m 0, m 1, m 2, m 0, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 0, p 2, m 1, m
    2], [⟨0,3,.negative⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.positive⟩], [.rewrite 0 [⟨0,4,.positive⟩, ⟨0,3,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨0,3,.negative⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨0,4,.positive⟩],
    .rewrite 1 [⟨0,3,.negative⟩, ⟨3,4,.positive⟩], .trim 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 2, p 2, p 1, p 3, m 2, m 1, p 3, m 2, m 2], [p 1, p 3, p 2, m 3, p 2, p
    3], [⟨1,2,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨2,4,.positive⟩, ⟨0,3,.negative⟩,
    ⟨1,3,.negative⟩, ⟨1,4,.negative⟩, ⟨1,3,.positive⟩], [.rewrite 6 [⟨3,4,.positive⟩, ⟨1,4,.negative⟩],
    .rewrite 1 [⟨2,4,.positive⟩, ⟨1,4,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,4,.negative⟩],
    .rewrite 7 [⟨0,1,.positive⟩, ⟨2,4,.positive⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩],
    .rewrite 7 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .insert 0 ⟨3,4,.negative⟩, .rewrite 9
    [⟨3,4,.negative⟩, ⟨0,4,.negative⟩], .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨0,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 6 [⟨2,3,.negative⟩, ⟨2,4,.positive⟩], .rewrite 9
    [⟨2,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 9 [⟨2,3,.negative⟩, ⟨0,4,.negative⟩], .rewrite 9
    [⟨2,3,.negative⟩, ⟨3,4,.positive⟩], .turn 3 0]⟩,
  ⟨[p 0, m 1, p 0, p 2, m 1, p 2, m 1, m 3, p 2, p 2, m 1, p 2, p 3, m 2], [p 1, p 3, p 2, m 3, p 2, p
    3], [⟨1,2,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨2,4,.positive⟩, ⟨0,3,.negative⟩,
    ⟨1,4,.negative⟩, ⟨1,4,.negative⟩, ⟨3,4,.negative⟩, ⟨1,3,.positive⟩, ⟨1,2,.positive⟩], [.rewrite 7
    [⟨1,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 9 [⟨3,4,.positive⟩, ⟨1,4,.negative⟩], .rewrite 6
    [⟨2,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1
    [⟨1,4,.negative⟩, ⟨0,4,.positive⟩], .rewrite 2 [⟨1,4,.negative⟩, ⟨1,3,.positive⟩], .rewrite 9
    [⟨0,1,.negative⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .rewrite 1
    [⟨0,1,.negative⟩, ⟨0,4,.positive⟩], .flype 6 1 3 3, .rewrite 0 [⟨3,4,.negative⟩, ⟨1,3,.positive⟩],
    .rewrite 1 [⟨0,3,.negative⟩, ⟨1,3,.positive⟩], .turn 0 9, .rewrite 2 [], .turn 0 4, .rewrite 0
    [⟨2,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨0,1,.positive⟩], .turn 0 7,
    .rewrite 2 [⟨1,3,.negative⟩, ⟨0,1,.positive⟩], .turn 0 6, .rewrite 3 [], .turn 4 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases2462A_checked : cases2462A.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
