import Proofs.FourStrandSquaredSevenOneUnitThree

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitMiddleThree_checked (sign : Sign) :
    sevenOneUnitMiddle (sevenOneUnitThinThree sign) = sevenOneUnitMiddleThree sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
