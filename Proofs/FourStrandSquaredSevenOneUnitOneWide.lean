import Proofs.FourStrandSquaredSevenOneUnitOne

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitWideOne_checked (sign : Sign) :
    sevenOneUnitWideCheck (sevenOneUnitMiddleOne sign) = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
