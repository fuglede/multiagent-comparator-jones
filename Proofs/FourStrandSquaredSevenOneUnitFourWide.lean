import Proofs.FourStrandSquaredSevenOneUnitFour

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitWideFour_checked (sign : Sign) :
    sevenOneUnitWideCheck (sevenOneUnitMiddleFour sign) = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
