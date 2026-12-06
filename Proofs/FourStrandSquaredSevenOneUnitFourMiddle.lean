import Proofs.FourStrandSquaredSevenOneUnitFour

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitMiddleFour_checked (sign : Sign) :
    sevenOneUnitMiddle (sevenOneUnitThinFour sign) = sevenOneUnitMiddleFour sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
