import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[5,4,2,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases5423C : List Case := [
  ⟨[p 0, p 0, p 0, p 1, m 0, m 2, p 1, m 0, m 3, m 3, p 2, m 1, m 1, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩], [.stabilize 0 .negative,
    .turn 0 8, .rewrite 0 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨4,5,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [], .rewrite 12
    [⟨0,1,.positive⟩, ⟨4,5,.negative⟩], .rewrite 12 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 12
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 12 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 2
    [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨4,5,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 2, p 1, m 0, m 3, p 2, m 1, m 1, m 3, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩], [.stabilize 0 .negative,
    .turn 0 8, .rewrite 0 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 14, .rewrite 2 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 3 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 4 [⟨3,4,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 5 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 6 [⟨4,5,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 7 [], .rewrite 12
    [⟨0,1,.positive⟩, ⟨4,5,.negative⟩], .rewrite 12 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 12
    [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 12 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 12
    [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 2 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨4,5,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 0, m 1, m 1, m 3, m 3, p 2, m 3], [p 3, p 2, m 1, m 2, m 3,
    m 1, m 2, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m 0, m 1],
    [⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.negative⟩,
    ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨0,1,.negative⟩, ⟨0,3,.negative⟩, ⟨3,4,.negative⟩], [.turn 3
    0, .stabilize 0 .positive, .rewrite 9 [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .rewrite 8
    [⟨1,2,.negative⟩, ⟨3,4,.negative⟩], .flypeMixed 1 2 3 3, .trim 5, .rewrite 5 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 9 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 9 [⟨1,3,.negative⟩,
    ⟨1,4,.positive⟩], .rewrite 6 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩,
    ⟨2,3,.negative⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 0, m 1, m 1, m 3, p 2, m 3, m 3], [],
    [⟨2,3,.negative⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,3,.positive⟩,
    ⟨3,4,.negative⟩, ⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.negative⟩,
    ⟨2,3,.negative⟩, ⟨2,4,.positive⟩], [.stabilize 6 .negative, .rewrite 6 [⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 1, .rewrite 0 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 2 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩],
    .turn 0 11, .rewrite 3 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 4 [], .trim 5,
    .rewrite 1 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 9 [⟨1,3,.negative⟩, ⟨1,4,.positive⟩], .rewrite 6 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩],
    .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩],
    .rewrite 1 [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .turn 1 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases5423C_checked : cases5423C.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
