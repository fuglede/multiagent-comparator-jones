import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem sevenFiveLongPairCheck_1_2 : sevenFiveLongPairCheck 1 2 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
