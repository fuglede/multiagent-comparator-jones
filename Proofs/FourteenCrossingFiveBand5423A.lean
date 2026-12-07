import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[5,4,2,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases5423A : List Case := [
  ⟨[p 0, p 0, m 1, p 0, m 1, m 0, m 2, p 1, p 0, m 3, m 3, p 2, p 1, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩, ⟨3,4,.negative⟩,
    ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .turn 0 9, .rewrite 0 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩],
    .turn 0 10, .rewrite 3 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩], .turn 0 9, .rewrite 4
    [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 8, .rewrite 5 [], .trim 2]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, m 0, m 2, p 1, p 0, m 3, m 3, p 2, m 1, m 3], [p 1, p 3, p 2, p 1, p 0,
    m 1, m 2, m 3, p 3, p 2, m 3],
    [⟨0,2,.negative⟩, ⟨0,2,.negative⟩, ⟨2,3,.negative⟩, ⟨0,4,.negative⟩, ⟨0,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨2,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.positive⟩, ⟨1,4,.positive⟩], [.rewrite
    1 [⟨2,3,.negative⟩, ⟨0,3,.negative⟩], .rewrite 2 [⟨3,4,.positive⟩, ⟨0,4,.negative⟩], .rewrite 7
    [⟨2,3,.negative⟩, ⟨0,3,.negative⟩], .flypeMixed 1 2 3 0, .rewrite 5 [⟨3,4,.positive⟩,
    ⟨2,4,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 7 [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨2,4,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩,
    ⟨3,4,.negative⟩], .trim 1, .turn 3 0]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, m 0, m 2, p 1, p 0, m 3, p 2, p 1, m 3, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩,
    ⟨0,1,.negative⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨0,1,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩], [.turn 0 5, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .turn 0 9, .rewrite 0 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.negative⟩, ⟨1,2,.negative⟩],
    .turn 0 10, .rewrite 3 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 9, .rewrite 4 [], .trim 2]⟩,
  ⟨[p 0, p 0, m 1, p 0, m 1, m 0, m 2, p 1, p 0, m 3, p 2, m 1, m 3, m 3], [m 2, p 3, p 2, p 1, m 0,
    m 1, m 2, m 3, p 3, m 2, m 3, m 1, m 1, p 2, m 1, m 2, p 2, m 1, m 2, p 3, p 2, p 1, m 0, m 1, m
    2, m 3, m 0, p 2, m 1, m 2],
    [⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩, ⟨0,1,.negative⟩, ⟨2,4,.positive⟩,
    ⟨2,3,.positive⟩, ⟨2,3,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,4,.negative⟩],
    [.stabilize 0 .negative, .rewrite 3 [⟨0,1,.negative⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .flypeMixed 9 2 7 1, .trim 5, .flypeMixed 9 2 4 4, .rewrite
    0 [⟨0,1,.negative⟩, ⟨2,4,.negative⟩], .rewrite 7 [⟨1,2,.negative⟩, ⟨0,3,.positive⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨0,3,.positive⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨1,3,.positive⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases5423A_checked : cases5423A.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
