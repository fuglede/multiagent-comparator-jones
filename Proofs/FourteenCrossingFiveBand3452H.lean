import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,4,5,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3452H : List Case := [
  ⟨[p 0, m 1, p 0, m 1, m 1, m 0, p 2, m 1, p 2, p 3, m 2, p 3, p 2, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [], .stabilize 9 .negative, .turn 0 12, .rewrite 0 [⟨4,5,.negative⟩, ⟨2,3,.negative⟩],
    .rewrite 1 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩], .turn 0 12, .rewrite 2 [], .trim 5, .rewrite 5
    [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .rewrite 0
    [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9,
    .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 8, .rewrite 3 [⟨2,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 7, .rewrite 4 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite
    5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 5, .rewrite 6 [], .rewrite 0 [⟨1,3,.positive⟩,
    ⟨2,3,.negative⟩], .trim 1]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 1, m 0, p 2, m 1, m 3, p 2, p 2, p 2, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [], .rewrite 3 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 0 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 5 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    6 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 7 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩],
    .turn 0 5, .rewrite 8 [], .rewrite 0 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .trim 1]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 1, m 0, p 2, m 1, p 2, p 2, p 3, m 2, p 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [], .stabilize 10 .negative, .turn 0 12, .rewrite 0 [⟨4,5,.negative⟩, ⟨2,3,.negative⟩],
    .rewrite 1 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩], .turn 0 12, .rewrite 2 [], .trim 5, .rewrite 4
    [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .rewrite 0
    [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9,
    .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 8, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 7, .rewrite 4 [⟨2,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite
    5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 5, .rewrite 6 [], .rewrite 0 [⟨1,3,.positive⟩,
    ⟨2,3,.negative⟩], .trim 1]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 1, m 0, p 2, m 1, p 2, m 3, p 2, p 2, p 2, m 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [], .rewrite 3 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 0 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 5 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    6 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 7 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩],
    .turn 0 5, .rewrite 8 [], .rewrite 0 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .trim 1]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 1, m 0, p 2, m 1, p 2, p 2, p 2, p 3, m 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [], .rewrite 3 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 0 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    6 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 7 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩],
    .turn 0 5, .rewrite 8 [], .rewrite 0 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .trim 1]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3452H_checked : cases3452H.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
