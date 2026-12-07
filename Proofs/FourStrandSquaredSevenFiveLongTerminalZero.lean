import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem sevenFiveLongPairCheck_0_6 : sevenFiveLongPairCheck 0 6 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
