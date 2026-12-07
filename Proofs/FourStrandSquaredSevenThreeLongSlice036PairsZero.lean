import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,3,6)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice036_zero : sevenThreeLongDifferenceCheckingPairs 0 3 6 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
