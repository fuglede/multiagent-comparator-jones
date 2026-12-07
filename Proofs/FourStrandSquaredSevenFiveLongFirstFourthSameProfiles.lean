import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- For equal first and fourth single squares, the second exponent has
the sign of the terminal exponent and the opposite sign from the third. -/
theorem sevenFiveLongPairSurvivors_zero_three_same :
    (sevenFiveLongPairSurvivors 0 3).all (fun w =>
      w[0]! != w[3]! || (w[1]!.sign == w[6]!.sign && w[1]!.sign == -w[2]!.sign)) = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
