import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[2,5,4,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases2543C : List Case := [
  ⟨[p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, p 2, m 1, m 1, p 3, m 2, p 3], [p 3, p 3],
    [⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨2,3,.positive⟩,
    ⟨1,4,.positive⟩, ⟨1,2,.positive⟩, ⟨2,3,.positive⟩], [.turn 1 0]⟩,
  ⟨[p 0, m 1, p 0, m 1, m 1, p 2, p 1, p 3, m 2, p 3, p 2, m 1, p 2, p 3], [p 3],
    [⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.positive⟩,
    ⟨1,3,.positive⟩, ⟨2,4,.positive⟩, ⟨2,3,.positive⟩], [.flypeMixed 2 2 7 0, .rewrite 7
    [⟨1,2,.negative⟩, ⟨0,1,.positive⟩], .trim 4]⟩,
  ⟨[p 0, m 1, p 0, m 1, p 2, m 1, p 3, p 2, p 1, p 1, p 2, m 3, p 2, m 3], [],
    [⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨1,2,.negative⟩, ⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩, ⟨3,4,.positive⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩,
    ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩], [.turn 0 5, .rewrite 0
    [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .turn 0 13,
    .rewrite 2 [], .turn 0 10, .rewrite 0 [⟨1,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1
    [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 11, .rewrite 2 [⟨2,4,.positive⟩, ⟨3,4,.positive⟩],
    .turn 0 10, .rewrite 3 [], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨3,4,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.negative⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨3,4,.negative⟩], .rewrite 2 [⟨1,4,.positive⟩, ⟨2,3,.positive⟩], .rewrite 9
    [⟨1,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 9 [⟨1,3,.positive⟩, ⟨2,3,.negative⟩], .stabilize 2
    .negative, .turn 0 10, .rewrite 0 [⟨4,5,.negative⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨2,4,.negative⟩, ⟨2,3,.negative⟩], .turn 0 10, .rewrite 2 [], .trim 5, .flypeMixed 0 1 2 4,
    .rewrite 2 [⟨3,4,.positive⟩, ⟨2,4,.negative⟩], .turn 0 6, .rewrite 0 [⟨1,4,.positive⟩,
    ⟨2,4,.positive⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨2,4,.positive⟩], .turn 0 7, .rewrite 2 []]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases2543C_checked : cases2543C.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
