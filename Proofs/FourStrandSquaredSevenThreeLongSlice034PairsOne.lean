import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,3,4)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice034_one : sevenThreeLongDifferenceCheckingPairs 0 3 4 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
