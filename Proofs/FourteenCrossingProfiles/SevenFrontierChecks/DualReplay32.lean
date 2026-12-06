import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay32 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, p 4, m 3, p 4, m 5, p 4, m 5], .reflect (.reverse (.band
    false [p 4, p 4, p 1, p 5, p 4, p 3, p 2, m 3, m 4, p 5, p 5]
    [⟨2,5,.negative⟩,⟨0,5,.negative⟩,⟨2,3,.negative⟩,⟨1,4,.negative⟩,⟨0,6,.negative⟩,⟨5,6,.positive⟩,⟨3,4,.positive⟩,⟨3,4,.positive⟩,⟨1,6,.positive⟩,⟨3,4,.positive⟩]
    [.rewrite 0 [⟨0,5,.negative⟩,⟨0,2,.negative⟩],.rewrite 1 [⟨2,3,.negative⟩,⟨0,3,.negative⟩],.trim
    2,.rewrite 1 [⟨0,5,.negative⟩,⟨1,3,.negative⟩],.rewrite 1
    [⟨4,5,.positive⟩,⟨1,3,.negative⟩],.rewrite 1 [⟨2,3,.positive⟩,⟨1,2,.negative⟩],.rewrite 2
    [⟨1,5,.positive⟩,⟨2,3,.positive⟩],.rewrite 8 [⟨1,5,.positive⟩,⟨2,5,.negative⟩],.trim 1,.turn 2
    0]))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay32_checked : dualReplay32.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
