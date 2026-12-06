import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(1,2,4)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice124_one : sevenThreeLongDifferenceWithBoundedCaps 1 2 4 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
