import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,1,3)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice013_zero :
    sevenThreeLongDifferenceWithTightRoots 0 1 3 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
