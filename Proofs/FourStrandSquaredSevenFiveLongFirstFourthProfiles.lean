import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- If the first and fourth single squares have opposite signs, the packed
bands force matching signs on the second and third exponents. -/
theorem sevenFiveLongPairSurvivors_zero_three_opposite :
    (sevenFiveLongPairSurvivors 0 3).all (fun w =>
      w[0]! != -w[3]! || w[1]!.sign == w[2]!.sign) = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
