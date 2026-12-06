import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(1,4,6)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice146_zero : sevenThreeLongDifferenceWithBoundedCaps 1 4 6 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
