import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(2,3,6)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice236_zero : sevenThreeLongDifferenceCheckingPairs 2 3 6 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
