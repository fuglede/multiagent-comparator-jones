import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[5,4,3,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases5432I : List Case := [
  ⟨[p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 0, m 3, p 2, p 1, m 3, p 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩], [.turn 0 7, .rewrite 0
    [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .turn 0 10, .rewrite 0
    [⟨0,3,.negative⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [⟨1,3,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 9, .rewrite 4 [⟨0,1,.negative⟩, ⟨2,3,.positive⟩], .turn 0 8, .rewrite
    5 [], .rewrite 3 [⟨3,4,.negative⟩, ⟨0,2,.positive⟩], .rewrite 1 [⟨2,3,.negative⟩,
    ⟨0,2,.positive⟩], .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 0 [⟨1,2,.negative⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .turn 0 9, .rewrite 2
    [⟨0,3,.positive⟩, ⟨0,2,.negative⟩], .turn 0 8, .rewrite 3 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .turn 0 7, .rewrite 4 [⟨0,3,.negative⟩, ⟨0,2,.negative⟩], .turn 0 6, .rewrite 5 [], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, p 2, p 1, m 0, p 3, m 2, m 1, p 3, m 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩], [.turn 0 7, .rewrite 0
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .rewrite 8
    [⟨3,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,3,.negative⟩], .rewrite 1
    [⟨0,2,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11
    [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 9
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, m 1, m 0, p 3, m 2, m 1, p 3, m 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩], [.turn 0 7, .rewrite 0
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .rewrite 11
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .turn 0 6, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 10, .rewrite 3 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .turn 0 9, .rewrite
    4 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 8, .rewrite 5 [], .rewrite 0 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 2 [⟨0,1,.positive⟩, ⟨0,2,.negative⟩], .rewrite 9 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .flypeMixed 1 2 5 0, .rewrite 9 [⟨0,2,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 8 [⟨0,2,.negative⟩, ⟨0,1,.positive⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .rewrite 9 [⟨0,3,.positive⟩, ⟨0,2,.negative⟩], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 0, p 3, m 2, m 1, p 3, m 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩], [.turn 0 7, .rewrite 0
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [], .rewrite 11
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .turn 0 6, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 10, .rewrite 3 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .turn 0 9, .rewrite
    4 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 8, .rewrite 5 [], .rewrite 0 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 8 [⟨2,3,.positive⟩,
    ⟨1,3,.negative⟩], .turn 0 5, .rewrite 0 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .turn 0 9, .rewrite 2 [⟨0,1,.negative⟩, ⟨2,3,.negative⟩],
    .turn 0 8, .rewrite 3 [⟨2,4,.positive⟩, ⟨2,3,.negative⟩], .turn 0 7, .rewrite 4 [], .trim 3]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases5432I_checked : cases5432I.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
