import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,2,5)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice025_zero :
    sevenThreeLongDifferenceWithTightRoots 0 2 5 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
