import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,5,4,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3542A : List Case := [
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, m 3, m 2, p 1, m 0, m 2, m 1, p 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩], [.turn 0 5, .rewrite 0
    [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [], .turn 0 8, .rewrite 0
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 7, .rewrite 4 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite
    5 [], .rewrite 2 [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 4 [⟨1,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 6 [⟨0,1,.positive⟩, ⟨0,2,.negative⟩], .rewrite 7 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .flypeMixed 1 2 6 0, .rewrite 4 [⟨0,4,.negative⟩, ⟨2,3,.negative⟩], .rewrite 7
    [⟨0,4,.negative⟩, ⟨1,3,.negative⟩], .rewrite 7 [⟨0,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 7
    [⟨0,4,.negative⟩, ⟨0,1,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, m 1, m 0, p 2, m 1, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 9, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [], .turn 0 11, .rewrite 0 [⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11, .rewrite 2
    [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [], .rewrite 9 [⟨1,2,.negative⟩,
    ⟨2,3,.negative⟩], .stabilize 2 .negative, .turn 0 10, .rewrite 0 [⟨4,5,.negative⟩,
    ⟨2,3,.negative⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .turn 0 10, .rewrite 2 [],
    .trim 5, .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 0 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 7, .rewrite 2 [⟨0,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite
    3 [], .rewrite 3 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 2 [⟨1,2,.negative⟩,
    ⟨0,3,.negative⟩], .flypeMixed 0 1 3 1, .rewrite 5 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 4
    [⟨3,4,.negative⟩, ⟨1,4,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨1,4,.negative⟩], .rewrite 5
    [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .turn 3 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 1, m 0, m 2, m 1, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 5, .rewrite 0
    [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [], .turn 0 4, .rewrite 0
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [], .flypeMixed 2 1 5 0,
    .rewrite 4 [⟨0,2,.positive⟩, ⟨0,4,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, m 3, m 2, p 1, m 0, m 2, p 1, p 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩], [.turn 0 5, .rewrite 0
    [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [], .turn 0 8, .rewrite 0
    [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 7, .rewrite 4 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite
    5 [], .flypeMixed 3 1 4 4, .rewrite 0 [⟨1,4,.negative⟩, ⟨2,4,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨2,4,.positive⟩], .turn 0 7, .rewrite 2 [⟨1,4,.negative⟩, ⟨2,4,.positive⟩],
    .turn 0 6, .rewrite 3 [], .rewrite 3 [⟨0,1,.positive⟩, ⟨0,4,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 1, m 0, m 2, p 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.turn 0 5, .rewrite 0
    [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [], .turn 0 4, .rewrite 0
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [], .turn 0 4, .rewrite 0
    [⟨1,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .turn 0 7,
    .rewrite 2 [⟨0,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 6, .rewrite 3 [], .turn 2 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3542A_checked : cases3542A.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
