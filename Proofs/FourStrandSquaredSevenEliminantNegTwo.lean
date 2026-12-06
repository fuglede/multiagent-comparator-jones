import Proofs.FourStrandSquaredSevenEliminantSigns

namespace Jones.TL₄.FoldKernelTransfer

/-- Certified sign exclusions with first capped exponent -2. -/
def sevenSecondEliminantInputsNegTwo : List SevenSecondEliminantInput :=
 [(-2,-3,-3,-1,-1,0),
  (-2,-3,-3,-1,-1,1),
  (-2,-3,3,1,1,0),
  (-2,-3,3,1,1,1),
  (-2,1,3,3,-1,0),
  (-2,1,3,3,-1,1),
  (-2,3,-3,1,1,0),
  (-2,3,-3,1,1,1),
  (-2,3,3,-1,-1,0),
  (-2,3,3,-1,-1,1)]

/-- Every input in this batch has a fixed nonzero sign. -/
theorem sevenSecondEliminantInputsNegTwo_checked :
    sevenSecondEliminantInputsNegTwo.all (·.rejected) = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
