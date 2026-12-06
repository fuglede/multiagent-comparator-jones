import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! A constant-block batch for longer runs at positions 0, 2, and 6. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem check_negTwo : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 (-1) (-2) = true := by
  decide +kernel

private theorem check_negOne : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 (-1) (-1) = true := by
  decide +kernel

private theorem check_one : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 (-1) 1 = true := by
  decide +kernel

private theorem check_two : sevenThreeLongSliceSubbatchWithConstantBlocks 0 2 6 1 3 (-1) 2 = true := by
  decide +kernel

/-- The batch with prescribed exponent `-1` at position one. -/
theorem sevenThreeLongSlice026_negOne : sevenThreeLongSliceBatchWithConstantBlocks 0 2 6 1 (-1) = true := by
  apply sevenThreeLongSliceBatchWithConstantBlocks_of_subbatches 0 2 6 1 3 (-1)
    (by decide) (by decide) (by decide) (by decide)
  intro f mem
  have cases : f = -2 ∨ f = -1 ∨ f = 1 ∨ f = 2 := by simpa using mem
  rcases cases with rfl | rfl | rfl | rfl
  · exact check_negTwo
  · exact check_negOne
  · exact check_one
  · exact check_two

end Jones.TL₄.FoldKernelTransfer
