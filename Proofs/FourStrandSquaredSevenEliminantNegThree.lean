import Proofs.FourStrandSquaredSevenEliminantSigns

namespace Jones.TL₄.FoldKernelTransfer

/-- Certified sign exclusions with first capped exponent -3. -/
def sevenSecondEliminantInputsNegThree : List SevenSecondEliminantInput :=
 [(-3,-3,-3,-1,-1,0),
  (-3,-3,-3,-1,-1,1),
  (-3,-3,-1,2,-1,0),
  (-3,-3,-1,2,-1,1),
  (-3,-3,2,-1,-1,0),
  (-3,-3,2,-1,-1,1),
  (-3,-3,3,1,1,0),
  (-3,-3,3,1,1,1),
  (-3,-2,-3,-1,-1,0),
  (-3,-2,-3,-1,-1,1),
  (-3,-2,-3,-1,3,0),
  (-3,-2,-3,-1,3,1),
  (-3,-2,-3,1,1,0),
  (-3,-2,-3,1,1,1),
  (-3,-2,3,1,1,0),
  (-3,-2,3,1,1,1),
  (-3,-1,-3,-1,-1,0),
  (-3,-1,-3,-1,-1,1),
  (-3,-1,-3,-1,3,0),
  (-3,-1,-3,-1,3,1),
  (-3,-1,-3,1,1,0),
  (-3,-1,-3,1,1,1),
  (-3,1,-3,-1,-1,0),
  (-3,1,-3,-1,-1,1),
  (-3,1,-3,-1,3,0),
  (-3,1,-3,-1,3,1),
  (-3,1,-3,1,1,0),
  (-3,2,-3,-1,-1,0),
  (-3,2,-3,-1,-1,1),
  (-3,2,-3,1,1,0),
  (-3,2,-3,1,1,1),
  (-3,2,3,-1,-1,0),
  (-3,2,3,-1,-1,1),
  (-3,3,-3,1,1,0),
  (-3,3,-3,1,1,1),
  (-3,3,1,-2,-1,0),
  (-3,3,1,-2,-1,1),
  (-3,3,2,-1,-1,0),
  (-3,3,2,-1,-1,1),
  (-3,3,3,-1,-1,0),
  (-3,3,3,-1,-1,1)]

/-- Every input in this batch has a fixed nonzero sign. -/
theorem sevenSecondEliminantInputsNegThree_checked :
    sevenSecondEliminantInputsNegThree.all (·.rejected) = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
