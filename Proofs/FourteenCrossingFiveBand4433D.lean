import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,4,3,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4433D : List Case := [
  ⟨[p 0, p 0, m 1, p 0, p 2, m 1, m 0, m 3, p 2, p 1, m 3, m 3, m 2, m 1], [p 1, m 0, m 1, p 1, m 0,
    m 1, m 0, m 1, m 0, m 1, m 2],
    [⟨0,4,.negative⟩, ⟨1,3,.negative⟩, ⟨2,4,.negative⟩, ⟨2,4,.negative⟩, ⟨1,3,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,3,.positive⟩, ⟨0,1,.positive⟩], [.flypeMixed 2 2 3 2, .rewrite 1
    [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .rewrite 2 [⟨0,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 7
    [⟨0,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 5
    [⟨1,3,.negative⟩, ⟨0,4,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨0,2,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, m 0, m 3, p 2, m 1, m 3, m 3, m 2, m 1], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [⟨4,5,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 8 [], .rewrite 11 [⟨4,5,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 7 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 3 [⟨1,2,.positive⟩, ⟨4,5,.negative⟩], .rewrite 12 [⟨1,2,.positive⟩, ⟨1,3,.negative⟩],
    .rewrite 12 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 2 [⟨4,5,.negative⟩, ⟨1,3,.negative⟩],
    .rewrite 1 [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 12 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 12 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, p 0, p 2, p 1, m 3, m 3, p 2, m 1, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩,
    ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩], [.turn 0 3, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .stabilize 2 .negative, .rewrite 11 [⟨1,2,.positive⟩, ⟨1,3,.positive⟩], .rewrite
    12 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 1, .rewrite 0 [⟨0,3,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 1 [⟨4,5,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 2 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 3 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 4 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 5 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 6 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    7 [], .rewrite 9 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .trim 5, .rewrite 6
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 2 [⟨0,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 9
    [⟨0,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 9
    [⟨2,3,.positive⟩, ⟨0,2,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, m 1, m 0, p 2, p 1, m 3, m 3, p 2, m 1, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩,
    ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [⟨4,5,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 8 [], .rewrite 10 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 1 [⟨4,5,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩],
    .turn 0 5, .rewrite 0 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .turn 0 12, .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11,
    .rewrite 3 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 10, .rewrite 4 [⟨1,3,.positive⟩,
    ⟨1,2,.negative⟩], .turn 0 9, .rewrite 5 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 8, .rewrite
    6 [⟨4,5,.negative⟩, ⟨1,2,.negative⟩], .turn 0 7, .rewrite 7 [], .turn 0 2, .rewrite 0
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 2 [], .rewrite 5 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .trim 5, .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,3,.positive⟩, ⟨1,3,.negative⟩], .trim 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4433D_checked : cases4433D.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
