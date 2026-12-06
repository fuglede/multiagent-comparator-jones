import Proofs.FourStrandSquaredSevenOneUnit

namespace Jones.TL₄.FoldKernelTransfer

/-! The single square is at position 4, numbered from zero. -/

def sevenOneUnitThinFour (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => [[-2,-2,-2,-2,1,2,2],
    [-2,-2,2,-2,1,2,2],
    [-2,2,-2,-2,1,2,2],
    [-2,2,2,-2,1,2,2]]
  | .negative => [[-2,-2,-2,2,-1,-2,2],
    [-2,-2,2,2,-1,-2,2],
    [-2,2,-2,2,-1,-2,2],
    [-2,2,2,2,-1,-2,2]]

def sevenOneUnitMiddleFour (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => [[-2,-3,-3,-3,1,3,2],
    [-3,-2,-3,-3,1,3,2],
    [-3,-3,-2,-3,1,3,2],
    [-3,-3,-3,-3,1,3,2],
    [-2,-3,3,-3,1,3,2],
    [-3,-2,3,-3,1,3,2],
    [-3,-3,2,-3,1,3,2],
    [-3,-3,3,-3,1,3,2],
    [-2,3,-3,-3,1,3,2],
    [-3,2,-3,-3,1,3,2],
    [-3,3,-2,-3,1,3,2],
    [-3,3,-3,-3,1,3,2],
    [-2,3,3,-3,1,3,2],
    [-3,2,3,-3,1,3,2],
    [-3,3,2,-3,1,3,2],
    [-3,3,3,-3,1,3,2]]
  | .negative => []

theorem sevenOneUnitThinFour_checked (sign : Sign) :
    sevenOneUnitThin 4 sign = sevenOneUnitThinFour sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
