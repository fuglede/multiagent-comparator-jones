import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,4,4,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4442I : List Case := [
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 0, p 2, p 1, p 3, m 2, p 3, m 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩], [.turn 0 6, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [], .rewrite 11 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩],
    .turn 0 5, .rewrite 0 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 9, .rewrite 4 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .turn 0 8, .rewrite 5 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 7, .rewrite
    6 [], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,2,.negative⟩], .rewrite 9 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .flypeMixed 1 2 4 0, .rewrite 8 [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 9
    [⟨2,3,.positive⟩, ⟨2,4,.positive⟩], .rewrite 9 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 8
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 8
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 9
    [⟨2,3,.positive⟩, ⟨2,4,.positive⟩], .rewrite 9 [⟨2,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 5
    [⟨1,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨0,1,.negative⟩], .flypeMixed 5
    2 8 3, .rewrite 6 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 3 [⟨1,2,.positive⟩, ⟨1,3,.negative⟩], .rewrite 9 [⟨1,2,.positive⟩,
    ⟨0,1,.positive⟩], .rewrite 5 [⟨0,1,.negative⟩, ⟨1,4,.positive⟩], .flypeMixed 9 2 7 0, .turn 0 7,
    .rewrite 0 [⟨0,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨0,1,.negative⟩],
    .turn 0 9, .rewrite 2 [], .rewrite 2 [⟨2,3,.negative⟩, ⟨1,3,.positive⟩], .rewrite 7
    [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .flypeMixed 1 2 4 3, .flypeMixed 3 2 7 0, .rewrite 2
    [⟨1,2,.negative⟩, ⟨2,4,.positive⟩], .rewrite 5 [⟨1,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 2
    [⟨1,4,.negative⟩, ⟨2,4,.positive⟩], .flypeMixed 1 2 3 2, .rewrite 7 [⟨2,4,.positive⟩,
    ⟨1,2,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 0, p 3, m 2, p 1, m 2, m 2, m 1, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩,
    ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 6, .rewrite 0
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [], .rewrite 10 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .turn 0 5, .rewrite 0 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .turn 0 10, .rewrite 3 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩],
    .turn 0 9, .rewrite 4 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 8, .rewrite 5
    [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .turn 0 7, .rewrite 6 [], .turn 0 2, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9,
    .rewrite 2 [⟨0,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 8, .rewrite 3 [], .flypeMixed 0 2 4 1,
    .rewrite 7 [⟨1,3,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 3, m 2, p 3, m 2, m 1, p 0, m 1, m 1, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩], [.stabilize 7 .negative,
    .rewrite 13 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 14 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩],
    .turn 0 4, .rewrite 0 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 14, .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 3 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 4 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 5 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 6 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 7 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 8 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite
    9 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite 10 [], .trim 5, .rewrite 11
    [⟨2,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 11 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 7
    [⟨0,1,.positive⟩, ⟨2,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,4,.positive⟩], .rewrite 3
    [⟨3,4,.negative⟩, ⟨0,1,.positive⟩], .rewrite 11 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 11
    [⟨2,3,.negative⟩, ⟨2,4,.positive⟩], .turn 0 5, .rewrite 0 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11, .rewrite 2 [⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 9, .rewrite
    4 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 8, .rewrite 5 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩],
    .turn 0 7, .rewrite 6 [], .trim 4, .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 8
    [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 3 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 3
    [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, p 3, m 2, p 3, m 2, m 1, p 0, m 1, m 1, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 3, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .turn 0 2, .rewrite 0
    [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [], .flypeMixed 7 2 7 0,
    .rewrite 7 [⟨0,1,.negative⟩, ⟨0,2,.positive⟩], .rewrite 9 [⟨0,1,.negative⟩, ⟨1,2,.positive⟩],
    .rewrite 2 [⟨0,1,.negative⟩, ⟨0,2,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨1,2,.positive⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4442I_checked : cases4442I.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
