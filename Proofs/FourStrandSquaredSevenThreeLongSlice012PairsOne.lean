import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,1,2)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice012_one : sevenThreeLongDifferenceCheckingPairs 0 1 2 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
