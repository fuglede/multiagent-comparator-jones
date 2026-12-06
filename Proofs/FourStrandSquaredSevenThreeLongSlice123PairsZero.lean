import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(1,2,3)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice123_zero : sevenThreeLongDifferenceCheckingPairs 1 2 3 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
