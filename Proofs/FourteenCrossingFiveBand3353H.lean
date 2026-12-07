import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,3,5,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3353H : List Case := [
  ⟨[p 0, p 0, p 1, m 0, p 2, p 2, p 1, p 3, m 2, m 2, m 1, m 3, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 3, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 9 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩],
    .turn 0 5, .rewrite 10 [], .turn 0 5, .rewrite 0 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 11, .rewrite 2 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩],
    .turn 0 10, .rewrite 3 [], .flypeMixed 7 2 3 4, .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 2 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 9 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 6 [⟨2,4,.negative⟩, ⟨0,4,.positive⟩],
    .rewrite 9 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 4 [⟨1,2,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨0,2,.negative⟩, ⟨3,4,.negative⟩], .rewrite 8 [⟨1,2,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 1 [⟨0,2,.negative⟩, ⟨3,4,.negative⟩], .rewrite 8 [⟨1,2,.positive⟩, ⟨0,4,.positive⟩],
    .rewrite 1 [⟨0,2,.negative⟩, ⟨2,4,.positive⟩]]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 2, p 1, m 3, m 2, m 2, m 1, p 3, p 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩], [.stabilize 8 .negative,
    .turn 0 5, .rewrite 0 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 14, .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 3 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 4 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 5 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 6 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 7 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 8 [], .rewrite 4 [⟨2,4,.negative⟩, ⟨2,3,.positive⟩], .turn
    0 1, .rewrite 0 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 12, .rewrite 2 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 3 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 10, .rewrite 4 [⟨3,4,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 9, .rewrite 5 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩], .turn 0 8, .rewrite
    6 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 7, .rewrite 7 [⟨4,5,.negative⟩, ⟨2,3,.positive⟩],
    .turn 0 6, .rewrite 8 [], .rewrite 9 [⟨4,5,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨2,3,.positive⟩], .rewrite 1
    [⟨3,4,.negative⟩, ⟨2,3,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 2, p 1, p 3, m 2, m 2, m 1, m 3, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.turn 0 3, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 9 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩],
    .turn 0 5, .rewrite 10 [], .turn 0 5, .rewrite 0 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 11, .rewrite 2 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩],
    .turn 0 10, .rewrite 3 [], .flypeMixed 7 2 3 4, .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 2 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩],
    .rewrite 9 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 6 [⟨2,4,.negative⟩, ⟨0,4,.positive⟩],
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,3,.negative⟩], .rewrite 4 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩],
    .turn 4 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 2, p 1, m 3, m 2, m 2, m 1, p 3, m 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩], [.stabilize 8 .negative,
    .turn 0 6, .rewrite 0 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 14, .rewrite 2 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 3 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 4 [⟨2,4,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 5 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 6 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 7 [], .rewrite 0
    [⟨2,3,.negative⟩, ⟨4,5,.negative⟩], .rewrite 12 [⟨2,3,.negative⟩, ⟨1,3,.positive⟩], .rewrite 12
    [⟨2,3,.negative⟩, ⟨3,4,.positive⟩], .rewrite 12 [⟨2,3,.negative⟩, ⟨3,4,.positive⟩], .rewrite 3
    [⟨4,5,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨2,3,.positive⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3353H_checked : cases3353H.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
