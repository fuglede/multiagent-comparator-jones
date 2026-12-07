import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
theorem sevenFiveLongPairCheck_2_3 : sevenFiveLongPairCheck 2 3 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
