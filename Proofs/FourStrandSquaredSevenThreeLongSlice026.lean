import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! Verified subbatches for longer runs at zero-based positions 0, 2, and 6. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Prescribing `-2` and `-2` at positions 1 and 3 leaves sixteen
short-exponent templates, all rejected by the checker. -/
theorem sevenThreeLongSlice026_negTwo_negTwo : sevenThreeLongSliceSubbatch 0 2 6 1 3 (-2) (-2) = true := by
  decide +kernel

private theorem negTwo_negOne : sevenThreeLongSliceSubbatch 0 2 6 1 3 (-2) (-1) = true := by
  decide +kernel

private theorem negTwo_one : sevenThreeLongSliceSubbatch 0 2 6 1 3 (-2) 1 = true := by
  decide +kernel

private theorem negTwo_two : sevenThreeLongSliceSubbatch 0 2 6 1 3 (-2) 2 = true := by
  decide +kernel

/-- The complete batch with prescribed exponent `-2` at position 1. -/
theorem sevenThreeLongSlice026_negTwo : sevenThreeLongSliceBatch 0 2 6 1 (-2) = true := by
  apply sevenThreeLongSliceBatch_of_subbatches 0 2 6 1 3 (-2) (by decide) (by decide) (by decide) (by decide)
  intro f mem
  have cases : f = -2 ∨ f = -1 ∨ f = 1 ∨ f = 2 := by simpa using mem
  rcases cases with rfl | rfl | rfl | rfl
  · exact sevenThreeLongSlice026_negTwo_negTwo
  · exact negTwo_negOne
  · exact negTwo_one
  · exact negTwo_two

end Jones.TL₄.FoldKernelTransfer
