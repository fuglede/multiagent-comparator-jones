import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,3,4,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4343K : List Case := [
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, p 1, p 3, p 3, m 2, m 2, m 2, m 1, m 3], [p 3, p 2],
    [⟨1,4,.negative⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.negative⟩, ⟨0,4,.negative⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩,
    ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩], [.rewrite 4
    [⟨3,4,.positive⟩, ⟨0,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,3,.negative⟩], .rewrite 4
    [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .rewrite 3 [⟨0,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1
    [⟨2,4,.negative⟩, ⟨1,2,.positive⟩], .rewrite 12 [⟨1,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 10
    [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite 2
    [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 13 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .turn 0 10,
    .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩],
    .turn 0 13, .rewrite 2 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 12, .rewrite 3 [], .rewrite 6
    [⟨2,3,.negative⟩, ⟨1,3,.positive⟩], .rewrite 11 [⟨2,3,.negative⟩, ⟨3,4,.negative⟩], .turn 0 4,
    .rewrite 0 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩],
    .turn 0 11, .rewrite 2 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 3
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 4 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩],
    .turn 0 8, .rewrite 5 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 6
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite 7 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩],
    .turn 0 5, .rewrite 8 [], .trim 3, .rewrite 7 [⟨2,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1 [],
    .trim 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, p 1, p 3, m 2, p 3, m 2, m 2, m 1, m 3], [p 3, p 2],
    [⟨1,4,.negative⟩, ⟨2,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,2,.negative⟩, ⟨0,4,.negative⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩], [.rewrite 4
    [⟨3,4,.positive⟩, ⟨0,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,3,.negative⟩], .rewrite 2
    [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 13 [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite 3
    [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 13 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 4
    [⟨0,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨1,2,.positive⟩], .rewrite 12
    [⟨1,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 3 [⟨2,3,.negative⟩, ⟨1,3,.positive⟩], .rewrite 13
    [⟨2,3,.negative⟩, ⟨3,4,.negative⟩], .turn 0 5, .rewrite 0 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13, .rewrite 2 [⟨0,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 11,
    .rewrite 4 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 5 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite
    7 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite 8 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩],
    .turn 0 6, .rewrite 9 [], .trim 3, .rewrite 9 [⟨2,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1
    []]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 2, p 3, m 2, m 1, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7 [], .rewrite 1 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩],
    .flypeMixed 1 2 10 3, .rewrite 11 [⟨2,3,.negative⟩, ⟨3,4,.positive⟩], .rewrite 9
    [⟨2,3,.negative⟩, ⟨1,3,.positive⟩], .rewrite 11 [⟨2,3,.negative⟩, ⟨3,4,.positive⟩], .rewrite 2
    [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .rewrite 2
    [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .rewrite 11 [⟨1,2,.negative⟩, ⟨2,3,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 2, m 2, m 2, m 1, p 3, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7 [], .rewrite 9 [⟨2,4,.positive⟩, ⟨0,1,.positive⟩],
    .flypeMixed 8 3 5 0, .rewrite 11 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .stabilize 0 .negative, .flypeMixed 8 3 7 3, .rewrite 7
    [⟨2,3,.positive⟩, ⟨3,4,.negative⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4343K_checked : cases4343K.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
