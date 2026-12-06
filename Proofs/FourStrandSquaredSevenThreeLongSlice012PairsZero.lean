import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,1,2)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice012_zero : sevenThreeLongDifferenceCheckingPairs 0 1 2 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
