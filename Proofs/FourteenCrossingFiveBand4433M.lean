import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,4,3,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4433M : List Case := [
  ⟨[p 0, p 0, m 1, m 0, p 2, m 1, m 0, p 3, m 2, m 1, m 1, p 2, p 3, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [⟨4,5,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 8 [], .rewrite 12 [⟨0,1,.positive⟩, ⟨4,5,.negative⟩],
    .rewrite 12 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 12 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩],
    .rewrite 12 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 12 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩],
    .turn 0 9, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 12, .rewrite 2 [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11,
    .rewrite 3 [], .rewrite 6 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 1 [⟨0,3,.negative⟩, ⟨0,1,.negative⟩], .flypeMixed 1 2 7 1, .rewrite
    10 [⟨0,1,.negative⟩, ⟨1,3,.negative⟩], .trim 5, .rewrite 9 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨2,4,.positive⟩],
    .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 6 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩],
    .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨2,4,.positive⟩],
    .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, m 0, p 3, m 2, m 1, m 1, p 2, p 3, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.negative⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [⟨4,5,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 8 [], .rewrite 12 [⟨0,1,.positive⟩, ⟨4,5,.negative⟩],
    .rewrite 12 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 12 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩],
    .rewrite 12 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 12 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩],
    .turn 0 9, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩,
    ⟨1,2,.negative⟩], .turn 0 12, .rewrite 2 [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .turn 0 11,
    .rewrite 3 [], .rewrite 4 [⟨1,2,.positive⟩, ⟨4,5,.negative⟩], .rewrite 10 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 10 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 10 [⟨1,2,.positive⟩,
    ⟨1,3,.positive⟩], .rewrite 10 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .trim 5, .rewrite 2
    [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 7 [⟨1,4,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨0,1,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨1,3,.negative⟩], .trim 2]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 0, p 3, p 2, m 1, m 1, m 2, p 3, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.stabilize 0 .negative,
    .turn 0 7, .rewrite 0 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [⟨4,5,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 8 [], .turn 0 6, .rewrite 0 [⟨0,3,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 1 [⟨0,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 12, .rewrite 2 [],
    .turn 0 7, .rewrite 0 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨0,3,.negative⟩,
    ⟨1,2,.positive⟩], .turn 0 10, .rewrite 2 [⟨0,3,.negative⟩, ⟨1,2,.positive⟩], .turn 0 9, .rewrite
    3 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩], .turn 0 8, .rewrite 4 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩],
    .turn 0 7, .rewrite 5 [⟨4,5,.negative⟩, ⟨1,2,.positive⟩], .turn 0 6, .rewrite 6
    [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .turn 0 5, .rewrite 7 [], .trim 1]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, p 0, m 3, p 2, m 1, m 1, m 2, p 3, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7 [], .rewrite 0 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 11, .rewrite 2 [], .turn 0 6, .rewrite 0
    [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨1,2,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨2,3,.negative⟩, ⟨1,2,.positive⟩], .turn 0 8, .rewrite 3 [⟨3,4,.positive⟩,
    ⟨1,2,.positive⟩], .turn 0 7, .rewrite 4 [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .turn 0 6, .rewrite
    5 [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .turn 0 5, .rewrite 6 [], .trim 1]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4433M_checked : cases4433M.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
