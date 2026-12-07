import Proofs.FourStrandSquaredSevenOneUnit

namespace Jones.TL₄.FoldKernelTransfer

/-! The single square is at position 1, numbered from zero. -/

def sevenOneUnitThinOne (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => []
  | .negative => [[-2,-1,2,-2,-2,-2,2],
    [-2,-1,2,-2,-2,2,2],
    [-2,-1,2,-2,2,-2,2],
    [-2,-1,2,-2,2,2,2],
    [-2,-1,2,2,-2,-2,2],
    [-2,-1,2,2,-2,2,2],
    [-2,-1,2,2,2,-2,2],
    [-2,-1,2,2,2,2,2]]

def sevenOneUnitMiddleOne (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => []
  | .negative => [[-3,-1,3,-2,-3,3,2],
    [-3,-1,3,-3,-2,3,2],
    [-3,-1,3,-3,-3,2,2],
    [-3,-1,3,-3,-3,3,2],
    [-3,-1,3,-2,3,3,2],
    [-3,-1,3,-3,2,3,2],
    [-3,-1,3,-3,3,2,2],
    [-3,-1,3,-3,3,3,2],
    [-3,-1,3,2,-3,3,2],
    [-3,-1,3,3,-2,3,2],
    [-3,-1,3,3,-3,2,2],
    [-3,-1,3,3,-3,3,2],
    [-3,-1,3,2,3,3,2],
    [-3,-1,3,3,2,3,2],
    [-3,-1,3,3,3,2,2],
    [-3,-1,3,3,3,3,2]]

theorem sevenOneUnitThinOne_checked (sign : Sign) :
    sevenOneUnitThin 1 sign = sevenOneUnitThinOne sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
