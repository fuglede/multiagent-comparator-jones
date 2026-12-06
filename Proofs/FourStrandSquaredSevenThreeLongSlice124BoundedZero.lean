import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(1,2,4)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice124_zero : sevenThreeLongDifferenceWithBoundedCaps 1 2 4 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
