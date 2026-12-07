import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(1,2,3)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice123_one : sevenThreeLongDifferenceCheckingPairs 1 2 3 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
