import Proofs.FourStrandSquaredSevenOneUnitTwo

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitMiddleTwo_checked (sign : Sign) :
    sevenOneUnitMiddle (sevenOneUnitThinTwo sign) = sevenOneUnitMiddleTwo sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
