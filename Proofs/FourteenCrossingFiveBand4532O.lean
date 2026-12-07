import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[4,5,3,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases4532O : List Case := [
  ⟨[p 0, p 0, m 1, p 0, m 2, p 1, m 0, p 3, p 2, m 1, m 1, m 1, m 2, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩], [.turn 0 8, .rewrite 0
    [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 12, .rewrite 3 [], .turn 0 6, .rewrite 0
    [⟨0,2,.negative⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨2,3,.negative⟩, ⟨1,2,.positive⟩], .turn 0 10, .rewrite 3 [⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩], .turn 0 9, .rewrite 4 [⟨2,3,.negative⟩, ⟨1,2,.positive⟩], .turn 0 8, .rewrite
    5 [⟨3,4,.positive⟩, ⟨1,2,.positive⟩], .turn 0 7, .rewrite 6 [⟨0,2,.positive⟩, ⟨1,2,.positive⟩],
    .turn 0 6, .rewrite 7 [⟨0,2,.positive⟩, ⟨1,2,.positive⟩], .turn 0 5, .rewrite 8 [], .trim 1]⟩,
  ⟨[p 0, p 0, p 1, m 0, p 2, p 1, m 0, p 1, m 3, p 2, m 1, m 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.turn 0 6, .rewrite 0
    [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [], .rewrite 11 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩],
    .rewrite 11 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 11 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩],
    .rewrite 11 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 2 [⟨3,4,.negative⟩, ⟨0,2,.negative⟩],
    .rewrite 2 [⟨1,2,.positive⟩, ⟨1,3,.negative⟩], .rewrite 11 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩],
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 2 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 11 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩],
    .rewrite 2 [⟨0,2,.positive⟩, ⟨1,2,.negative⟩], .turn 0 1, .rewrite 0 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 11, .rewrite 2 [],
    .rewrite 6 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 2, m 1, p 0, m 1, m 1, m 3, p 2, m 1, m 3, m 2], [m 0, p 2, m 1, m 2, m
    3],
    [⟨1,3,.positive⟩, ⟨1,3,.positive⟩, ⟨1,3,.positive⟩, ⟨0,4,.negative⟩, ⟨0,2,.negative⟩,
    ⟨3,4,.negative⟩, ⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.negative⟩,
    ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨0,1,.positive⟩, ⟨0,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨1,3,.positive⟩, ⟨0,4,.positive⟩], .turn 0 12, .rewrite 3 [], .turn 0 7, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 3 [⟨1,4,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 4 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite
    5 [], .flypeMixed 6 3 6 4, .flypeMixed 4 3 4 3, .flypeMixed 7 2 8 0, .rewrite 0
    [⟨0,1,.negative⟩, ⟨0,2,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨0,2,.positive⟩], .rewrite 1
    [⟨0,1,.negative⟩, ⟨0,2,.positive⟩], .rewrite 6 [⟨0,4,.negative⟩, ⟨0,1,.negative⟩], .flypeMixed 6
    3 7 3, .rewrite 9 [⟨2,3,.negative⟩, ⟨0,3,.positive⟩], .turn 3 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases4532O_checked : cases4532O.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
