import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,4,6)` certificate at alternating difference 0. -/
theorem sevenThreeLongSlice046_zero : sevenThreeLongDifferenceWithBoundedCaps 0 4 6 0 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
