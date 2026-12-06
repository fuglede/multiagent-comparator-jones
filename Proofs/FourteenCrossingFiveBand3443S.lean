import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,4,4,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3443S : List Case := [
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 1, p 3, p 3, m 2, m 2, p 1, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 12, .rewrite 3 [⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 11, .rewrite 4 [], .turn 0 1, .rewrite 0 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2
    [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 10, .rewrite 3 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩],
    .turn 0 9, .rewrite 4 [], .turn 0 7, .rewrite 0 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 2 [], .trim 2]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 1, p 3, p 3, m 2, m 2, p 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .turn 0 14, .rewrite 2 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 12, .rewrite 4 [], .turn 0 10, .rewrite 0
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 12,
    .rewrite 2 [], .rewrite 8 [⟨1,4,.negative⟩, ⟨1,3,.positive⟩], .trim 5, .rewrite 8
    [⟨2,3,.negative⟩, ⟨1,4,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨0,4,.negative⟩], .rewrite 4
    [⟨2,3,.negative⟩, ⟨0,1,.positive⟩], .rewrite 9 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 5,
    .rewrite 0 [⟨1,2,.negative⟩, ⟨1,3,.positive⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨1,3,.positive⟩],
    .turn 0 9, .rewrite 2 [⟨0,4,.negative⟩, ⟨1,3,.positive⟩], .turn 0 8, .rewrite 3
    [⟨0,3,.positive⟩, ⟨1,3,.positive⟩], .turn 0 7, .rewrite 4 [], .rewrite 6 [⟨3,4,.positive⟩,
    ⟨0,4,.negative⟩], .turn 2 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, p 2, p 1, p 1, p 3, p 3, m 2, m 2, m 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.stabilize 0 .negative,
    .turn 0 9, .rewrite 0 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 14, .rewrite 2 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 3 [], .rewrite 9 [⟨2,4,.negative⟩, ⟨2,3,.positive⟩], .turn 0 1, .rewrite 0
    [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 12,
    .rewrite 2 [], .trim 5, .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.positive⟩], .flypeMixed 7 2 4 0,
    .rewrite 9 [⟨0,1,.positive⟩, ⟨0,3,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨0,3,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .flypeMixed 0 1 7 3, .rewrite 6 [⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩]]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, m 1, m 3, m 2, m 2, p 1, p 3, p 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 12, .rewrite 3 [⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 11, .rewrite 4 [], .turn 0 1, .rewrite 0 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2
    [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 10, .rewrite 3 [], .turn 0 1, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 7, .rewrite 4 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 6, .rewrite
    5 [], .trim 2]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3443S_checked : cases3443S.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
