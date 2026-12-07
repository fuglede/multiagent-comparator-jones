import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[2,5,4,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases2543A : List Case := [
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, m 3, p 2, m 3, p 2, m 1, m 1, p 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [], .flypeMixed 1 1 9 4,
    .rewrite 0 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 11 [⟨3,4,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 11 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 11 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, m 3, p 2, m 3, p 2, p 1, p 1, m 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [], .turn 0 2, .rewrite 0
    [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 2 [], .rewrite 0 [⟨1,2,.negative⟩, ⟨0,2,.positive⟩], .rewrite 9 [⟨1,2,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 9 [⟨1,2,.negative⟩, ⟨2,3,.positive⟩], .rewrite 4 [⟨1,2,.negative⟩,
    ⟨0,2,.positive⟩], .rewrite 9 [⟨0,1,.negative⟩, ⟨0,2,.positive⟩], .flypeMixed 1 2 9 0, .rewrite 9
    [⟨1,2,.negative⟩, ⟨0,1,.positive⟩]]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 3, p 2, m 1, m 1, m 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨1,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [], .turn 0 2, .rewrite 0
    [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 2 [], .stabilize 4 .negative, .turn 0 10, .rewrite 0 [⟨4,5,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨1,2,.negative⟩], .turn 0 10, .rewrite 2 [],
    .trim 5, .rewrite 0 [⟨2,3,.positive⟩, ⟨1,4,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩,
    ⟨1,4,.positive⟩], .trim 4]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases2543A_checked : cases2543A.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
