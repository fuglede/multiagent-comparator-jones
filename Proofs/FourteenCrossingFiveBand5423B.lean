import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[5,4,2,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases5423B : List Case := [
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 0, p 0, p 1, p 1, m 3, m 3, p 2, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩,
    ⟨3,4,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩], [.turn 0 3, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .stabilize 2 .negative, .rewrite 10 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite
    1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 1, m 0, m 2, m 1, p 0, p 0, p 1, p 1, m 3, p 2, m 3, m 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨2,3,.negative⟩,
    ⟨1,2,.negative⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨1,2,.positive⟩,
    ⟨3,4,.negative⟩, ⟨2,3,.positive⟩, ⟨3,4,.negative⟩, ⟨3,4,.negative⟩], [.turn 0 3, .rewrite 0
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.negative⟩, ⟨0,1,.negative⟩], .turn 0 13,
    .rewrite 2 [], .stabilize 2 .negative, .rewrite 10 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite
    1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩]]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 0, m 1, p 0, m 1, p 2, m 1, p 3, p 3, m 2, p 3], [p 2, p 1, p 3, p 2, p 1,
    p 0, m 1, m 2, m 3, p 2, p 1, m 2, p 2, p 2, p 3, p 3],
    [⟨0,3,.negative⟩, ⟨1,4,.negative⟩, ⟨2,4,.negative⟩, ⟨1,2,.negative⟩, ⟨2,4,.positive⟩,
    ⟨0,1,.positive⟩, ⟨2,4,.positive⟩, ⟨1,2,.positive⟩], [.trim 3]⟩,
  ⟨[p 0, p 0, m 1, m 0, m 0, m 1, p 0, m 1, p 2, m 1, p 3, m 2, p 3, p 3], [p 2, p 1, m 2, p 2, p 3,
    p 3, p 3],
    [⟨0,1,.negative⟩, ⟨0,3,.negative⟩, ⟨1,3,.negative⟩, ⟨0,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,4,.negative⟩], [.rewrite 2 [⟨0,1,.positive⟩,
    ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨3,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 5 [⟨2,3,.positive⟩,
    ⟨0,1,.positive⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨0,2,.negative⟩], .rewrite 3 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩,
    ⟨1,3,.positive⟩], .turn 1 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases5423B_checked : cases5423B.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
