import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,4,3,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4433T : List Case := [
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, m 1, m 1, m 3, m 3, p 2, m 1, p 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite
    8 [], .rewrite 11 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 11 [⟨2,3,.negative⟩, ⟨2,4,.positive⟩], .turn 0 6, .rewrite 0
    [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩], .turn 0 9, .rewrite 4 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .turn 0 8, .rewrite
    5 [], .trim 4]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, m 1, m 1, p 3, p 2, m 1, p 2, m 3, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩], [.turn 0 8, .rewrite 0
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [], .rewrite 11
    [⟨2,3,.negative⟩, ⟨2,4,.positive⟩], .turn 0 7, .rewrite 0 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 11, .rewrite 2 [⟨3,4,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 9, .rewrite
    4 [], .flypeMixed 0 1 4 2, .flypeMixed 1 3 4 0, .rewrite 9 [⟨0,1,.positive⟩, ⟨2,4,.negative⟩],
    .rewrite 1 [⟨1,2,.positive⟩, ⟨1,4,.negative⟩], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, m 1, m 1, p 2, m 3, m 3, p 2, p 1, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 14, .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 12, .rewrite 4 [], .rewrite 8
    [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .turn 0 1, .rewrite 0 [⟨2,4,.negative⟩, ⟨2,3,.negative⟩],
    .rewrite 1 [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .turn 0 12, .rewrite 2 [⟨1,2,.positive⟩,
    ⟨2,3,.negative⟩], .turn 0 11, .rewrite 3 [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .turn 0 10,
    .rewrite 4 [], .trim 3]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, m 1, m 1, p 2, m 3, p 2, p 1, m 3, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 14, .rewrite 2 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 3 [], .rewrite 9 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .turn 0 1, .rewrite 0
    [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .turn 0 12,
    .rewrite 2 [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .turn 0 11, .rewrite 3 [⟨2,4,.negative⟩,
    ⟨2,3,.negative⟩], .turn 0 10, .rewrite 4 [], .trim 3]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4433T_checked : cases4433T.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
