import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,4,5,2]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3452L : List Case := [
  ⟨[p 0, p 0, p 1, p 1, m 0, m 2, m 2, m 3, p 2, m 1, p 2, m 1, p 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩], [.turn 0 4, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 9 [], .turn 0 11, .rewrite 0
    [⟨0,1,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 10, .rewrite 3 [], .turn 0 6, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9,
    .rewrite 2 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 8, .rewrite 3 [⟨2,4,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 7, .rewrite 4 [], .flypeMixed 5 2 7 1, .rewrite 0 [⟨1,2,.negative⟩,
    ⟨1,4,.positive⟩], .turn 1 0]⟩,
  ⟨[p 0, p 0, m 1, m 1, m 0, m 2, m 2, p 3, m 2, p 1, m 2, p 1, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 4, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨0,2,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 9 [], .turn 0 5, .rewrite 0
    [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨2,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 3 [⟨0,2,.positive⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 4 [], .rewrite 0 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨1,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 9, .rewrite 2 [⟨1,3,.negative⟩,
    ⟨2,3,.positive⟩], .turn 0 8, .rewrite 3 [], .flypeMixed 6 2 7 1, .rewrite 0 [⟨1,2,.negative⟩,
    ⟨1,3,.positive⟩], .trim 3]⟩,
  ⟨[p 0, p 0, p 1, p 1, m 0, m 2, m 2, p 3, p 2, m 1, p 2, m 1, m 3, p 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩,
    ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.turn 0 4, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 12, .rewrite 3 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 4 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 5 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 6 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 7 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    8 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 9 [], .turn 0 5, .rewrite 0
    [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨3,4,.positive⟩], .turn 0 11,
    .rewrite 2 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10, .rewrite 3 [⟨0,2,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 9, .rewrite 4 [], .rewrite 0 [⟨0,1,.positive⟩, ⟨2,3,.positive⟩],
    .rewrite 1 [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .turn 0 9, .rewrite 2 [⟨1,3,.positive⟩,
    ⟨2,3,.positive⟩], .turn 0 8, .rewrite 3 [], .flypeMixed 6 2 7 1, .rewrite 0 [⟨1,2,.negative⟩,
    ⟨1,3,.positive⟩], .trim 3]⟩,
  ⟨[p 0, p 0, m 1, p 2, p 2, p 1, m 0, p 1, m 2, p 3, m 2, m 1, p 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨2,3,.negative⟩, ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.negative⟩], [.turn 0 2, .rewrite 0
    [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 5 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    6 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 7 [], .flypeMixed 1 2 9 1, .rewrite 7
    [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 6 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, m 1, m 2, m 2, p 1, m 0, p 1, p 2, m 3, p 2, m 1, m 3, m 2], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩,
    ⟨2,3,.positive⟩, ⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩], [.turn 0 2, .rewrite 0
    [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .rewrite 0 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .turn 0 11, .rewrite 2 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 10,
    .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .turn 0 9, .rewrite 4 [⟨0,2,.negative⟩,
    ⟨0,1,.negative⟩], .turn 0 8, .rewrite 5 [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .turn 0 7, .rewrite
    6 [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .turn 0 6, .rewrite 7 [], .flypeMixed 1 2 9 1, .rewrite 5
    [⟨3,4,.negative⟩, ⟨0,2,.negative⟩], .rewrite 2 [⟨0,1,.negative⟩, ⟨2,3,.negative⟩], .rewrite 9
    [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .rewrite 2 [⟨0,1,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨2,3,.negative⟩]]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3452L_checked : cases3452L.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
