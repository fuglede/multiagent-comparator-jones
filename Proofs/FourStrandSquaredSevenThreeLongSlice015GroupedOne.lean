import Proofs.FourStrandSquaredSevenThreeLongCheck

namespace Jones.TL₄.FoldKernelTransfer

private theorem residue1 : sevenThreeLongDifferenceBatchAfterModFour 0 1 5 2 1 1 = true := by
  decide +kernel

private theorem residue2 : sevenThreeLongDifferenceBatchAfterModFour 0 1 5 2 1 2 = true := by
  decide +kernel

private theorem residue3 : sevenThreeLongDifferenceBatchAfterModFour 0 1 5 2 1 3 = true := by
  decide +kernel

/-- The `(0,1,5)` certificate for alternating difference 1. -/
theorem sevenThreeLongSlice015_one : sevenThreeLongDifferenceAfterModFour 0 1 5 1 = true := by
  apply sevenThreeLongDifferenceAfterModFour_of_batches 0 1 5 2 1 (by decide) (by decide) (by decide)
  intro r mem
  have cases : r = 1 ∨ r = 2 ∨ r = 3 := by simpa using mem
  rcases cases with rfl | rfl | rfl
  · exact residue1
  · exact residue2
  · exact residue3

end Jones.TL₄.FoldKernelTransfer
