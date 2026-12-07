import Proofs.FourStrandSquaredSevenOneUnitTwo

namespace Jones.TL₄.FoldKernelTransfer

theorem sevenOneUnitWideTwo_checked (sign : Sign) :
    sevenOneUnitWideCheck (sevenOneUnitMiddleTwo sign) = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
