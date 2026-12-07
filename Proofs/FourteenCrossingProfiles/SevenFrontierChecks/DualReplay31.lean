import Proofs.FourteenCrossingSevenSigningBatches

/-! A shortening through a conjugate band presentation. -/

namespace Jones.FourteenCrossing.SevenFrontier

private def p (i : Fin 6) : Crossing 6 := ⟨i,.positive⟩
private def m (i : Fin 6) : Crossing 6 := ⟨i,.negative⟩

def dualReplay31 : SevenShortening :=
  ⟨[p 0, p 0, m 1, p 0, m 2, m 1, p 3, m 2, p 4, m 5, p 4, m 3, p 4, m 5], .mirror (.band false [p
    4, p 5, p 2, p 4, p 3, m 4, p 5]
    [⟨0,1,.negative⟩,⟨3,5,.negative⟩,⟨0,1,.negative⟩,⟨1,4,.negative⟩,⟨0,5,.negative⟩,⟨5,6,.positive⟩,⟨2,4,.positive⟩,⟨1,5,.positive⟩,⟨4,6,.positive⟩,⟨2,4,.positive⟩]
    [.trim 3,.rewrite 6 [⟨2,3,.positive⟩,⟨2,5,.positive⟩],.rewrite 6
    [⟨2,3,.positive⟩,⟨4,5,.positive⟩],.rewrite 1 [⟨1,5,.positive⟩,⟨4,5,.positive⟩],.rewrite 6
    [⟨0,4,.negative⟩,⟨1,3,.negative⟩],.rewrite 1 [⟨2,3,.positive⟩,⟨1,2,.negative⟩],.rewrite 5
    [⟨0,1,.negative⟩,⟨2,5,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨2,5,.positive⟩],.rewrite 7
    [⟨0,1,.negative⟩,⟨2,3,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨2,3,.positive⟩],.rewrite 7
    [⟨0,1,.negative⟩,⟨4,5,.positive⟩],.rewrite 1 [⟨0,1,.negative⟩,⟨4,5,.positive⟩],.rewrite 7
    [⟨0,5,.negative⟩,⟨1,5,.positive⟩],.rewrite 1 [⟨0,5,.negative⟩,⟨1,5,.positive⟩],.rewrite 7
    [⟨0,5,.negative⟩,⟨1,2,.negative⟩],.rewrite 1 [⟨0,5,.negative⟩,⟨1,2,.negative⟩],.rewrite 1
    [⟨1,5,.positive⟩,⟨2,5,.negative⟩],.trim 1,.rewrite 5 [⟨0,4,.negative⟩,⟨1,2,.positive⟩],.rewrite
    1 [⟨0,4,.negative⟩,⟨1,2,.positive⟩],.rewrite 1 [⟨2,4,.negative⟩,⟨1,2,.positive⟩],.rewrite 3
    [⟨2,4,.positive⟩,⟨1,2,.positive⟩],.rewrite 6 [⟨3,4,.positive⟩,⟨1,2,.positive⟩],.rewrite 7
    [⟨3,4,.positive⟩,⟨2,3,.negative⟩],.turn 4 0])⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem dualReplay31_checked : dualReplay31.check = true := by decide +kernel

end Jones.FourteenCrossing.SevenFrontier
