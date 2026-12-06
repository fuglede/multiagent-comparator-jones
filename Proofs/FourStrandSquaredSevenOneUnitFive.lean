import Proofs.FourStrandSquaredSevenOneUnit

namespace Jones.TL₄.FoldKernelTransfer

/-! The single square is at position 5, numbered from zero. -/

def sevenOneUnitThinFive (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => []
  | .negative => [[-2,-2,-2,-2,-2,-1,2],
    [-2,-2,-2,2,-2,-1,2],
    [-2,-2,2,-2,-2,-1,2],
    [-2,-2,2,2,-2,-1,2],
    [-2,2,-2,-2,-2,-1,2],
    [-2,2,-2,2,-2,-1,2],
    [-2,2,2,-2,-2,-1,2],
    [-2,2,2,2,-2,-1,2]]

def sevenOneUnitMiddleFive (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => []
  | .negative => []

theorem sevenOneUnitThinFive_checked (sign : Sign) :
    sevenOneUnitThin 5 sign = sevenOneUnitThinFive sign := by
  cases sign <;> decide +kernel

theorem sevenOneUnitMiddleFive_checked (sign : Sign) :
    sevenOneUnitMiddle (sevenOneUnitThinFive sign) = sevenOneUnitMiddleFive sign := by
  cases sign <;> decide +kernel

theorem sevenOneUnitWideFive_checked (sign : Sign) :
    sevenOneUnitWideCheck (sevenOneUnitMiddleFive sign) = true := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
