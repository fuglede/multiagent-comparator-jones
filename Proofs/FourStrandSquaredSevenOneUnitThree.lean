import Proofs.FourStrandSquaredSevenOneUnit

namespace Jones.TL₄.FoldKernelTransfer

/-! The single square is at position 3, numbered from zero. -/

def sevenOneUnitThinThree (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => [[-2,-2,2,1,-2,-2,2],
    [-2,-2,2,1,-2,2,2],
    [-2,2,2,1,-2,-2,2],
    [-2,2,2,1,-2,2,2]]
  | .negative => [[-2,-2,-2,-1,2,-2,2],
    [-2,-2,-2,-1,2,2,2],
    [-2,2,-2,-1,2,-2,2],
    [-2,2,-2,-1,2,2,2]]

def sevenOneUnitMiddleThree (sign : Sign) : List (List Int) :=
  match sign with
  | .positive => [[-2,-3,3,1,-3,3,2],
    [-3,-2,3,1,-3,3,2],
    [-3,-3,3,1,-3,2,2],
    [-3,-3,3,1,-3,3,2],
    [-2,3,3,1,-3,3,2],
    [-3,2,3,1,-3,3,2],
    [-3,3,3,1,-3,2,2],
    [-3,3,3,1,-3,3,2]]
  | .negative => [[-2,-3,-3,-1,3,3,2],
    [-3,-2,-3,-1,3,3,2],
    [-3,-3,-3,-1,3,2,2],
    [-3,-3,-3,-1,3,3,2],
    [-2,3,-3,-1,3,3,2],
    [-3,2,-3,-1,3,3,2],
    [-3,3,-3,-1,3,2,2],
    [-3,3,-3,-1,3,3,2]]

theorem sevenOneUnitThinThree_checked (sign : Sign) :
    sevenOneUnitThin 3 sign = sevenOneUnitThinThree sign := by
  cases sign <;> decide +kernel

end Jones.TL₄.FoldKernelTransfer
