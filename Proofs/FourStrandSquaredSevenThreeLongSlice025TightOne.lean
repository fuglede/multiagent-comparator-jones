import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,2,5)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice025_one :
    sevenThreeLongDifferenceWithTightRoots 0 2 5 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
