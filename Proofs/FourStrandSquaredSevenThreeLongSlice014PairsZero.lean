import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,1,4)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice014_zero : sevenThreeLongDifferenceCheckingPairs 0 1 4 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
