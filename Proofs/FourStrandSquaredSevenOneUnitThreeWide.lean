import Proofs.FourStrandSquaredSevenOneUnitThree

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitWideThree_checked (sign : Sign) :
    sevenOneUnitWideCheck (sevenOneUnitMiddleThree sign) = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
