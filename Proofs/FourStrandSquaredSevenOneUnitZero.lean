import Proofs.FourStrandSquaredSevenOneUnit

namespace Jones.TL₄.FoldKernelTransfer

/-! The single square is at position 0, numbered from zero. -/

def sevenOneUnitThinZero (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => []
  | .negative => []

def sevenOneUnitMiddleZero (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => []
  | .negative => []

theorem sevenOneUnitThinZero_checked (sign : Sign) :
    sevenOneUnitThin 0 sign = sevenOneUnitThinZero sign := by
  cases sign <;> decide +kernel

theorem sevenOneUnitMiddleZero_checked (sign : Sign) :
    sevenOneUnitMiddle (sevenOneUnitThinZero sign) = sevenOneUnitMiddleZero sign := by
  cases sign <;> decide +kernel

theorem sevenOneUnitWideZero_checked (sign : Sign) :
    sevenOneUnitWideCheck (sevenOneUnitMiddleZero sign) = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
