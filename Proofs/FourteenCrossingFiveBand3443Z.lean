import Proofs.FourteenCrossingFiveBandReplay

/-! Checked band shortenings for the five-strand `[3,4,4,3]` profile. -/

namespace Jones.FourteenCrossing.FiveBandCases

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

def cases3443Z : List Case := [
  ⟨[p 0, p 0, p 1, m 0, p 1, p 1, m 2, p 1, m 3, m 2, m 2, m 2, p 3, p 3], [],
    [⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩, ⟨0,1,.negative⟩, ⟨1,2,.positive⟩,
    ⟨1,2,.positive⟩, ⟨2,3,.negative⟩, ⟨1,2,.positive⟩, ⟨3,4,.negative⟩, ⟨2,3,.negative⟩,
    ⟨2,3,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.turn 0 13, .rewrite 0
    [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨3,4,.positive⟩], .turn 0 13,
    .rewrite 2 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 12, .rewrite 3 [⟨0,1,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 11, .rewrite 4 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 10,
    .rewrite 5 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 9, .rewrite 6 [⟨2,4,.negative⟩,
    ⟨3,4,.positive⟩], .turn 0 8, .rewrite 7 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .turn 0 7, .rewrite
    8 [], .flypeMixed 4 2 3 0, .rewrite 11 [⟨0,1,.negative⟩, ⟨3,4,.positive⟩], .rewrite 0
    [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨0,1,.negative⟩], .turn 0 11,
    .rewrite 2 [], .rewrite 8 [⟨0,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨3,4,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨2,3,.positive⟩], .trim 4]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem cases3443Z_checked : cases3443Z.all Case.check = true := by decide +kernel

end Jones.FourteenCrossing.FiveBandCases
