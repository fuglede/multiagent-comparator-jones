import Proofs.FourStrandSquaredSevenOneUnitOne

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitMiddleOne_checked (sign : Sign) :
    sevenOneUnitMiddle (sevenOneUnitThinOne sign) = sevenOneUnitMiddleOne sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
