import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,2,3)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice023_one :
    sevenThreeLongDifferenceWithTightRoots 0 2 3 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
