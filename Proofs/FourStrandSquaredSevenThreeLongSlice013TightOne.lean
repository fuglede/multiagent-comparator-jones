import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

/-- The `(0,1,3)` certificate at alternating difference 1. -/
theorem sevenThreeLongSlice013_one :
    sevenThreeLongDifferenceWithTightRoots 0 1 3 1 = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
