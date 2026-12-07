import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,4,6)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice046_one : sevenThreeLongDifferenceWithBoundedCaps 0 4 6 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
