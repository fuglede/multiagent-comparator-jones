import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(2,3,6)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice236_one : sevenThreeLongDifferenceCheckingPairs 2 3 6 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
