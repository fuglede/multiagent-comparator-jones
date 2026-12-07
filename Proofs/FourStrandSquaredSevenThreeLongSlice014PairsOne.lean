import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,1,4)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice014_one : sevenThreeLongDifferenceCheckingPairs 0 1 4 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
