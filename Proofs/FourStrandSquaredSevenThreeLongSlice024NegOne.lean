import Proofs.FourStrandSquaredSevenThreeLongCheck

/-! A trace-prefiltered batch for longer runs at positions 0, 2, and 4. -/

namespace Jones.TL₄.FoldKernelTransfer

private theorem check_negTwo : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-1) (-2) = true := by
  decide +kernel

private theorem check_negOne : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-1) (-1) = true := by
  decide +kernel

private theorem check_one : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-1) 1 = true := by
  decide +kernel

private theorem check_two : sevenThreeLongSliceSubbatchWithTracePrefilter 0 2 4 1 3 (-1) 2 = true := by
  decide +kernel

/-- The batch with prescribed exponent `-1` at position one. -/
theorem sevenThreeLongSlice024_negOne : sevenThreeLongSliceBatchWithConstantBlocks 0 2 4 1 (-1) = true := by
  apply sevenThreeLongSliceBatchWithConstantBlocks_of_subbatches 0 2 4 1 3 (-1)
    (by decide) (by decide) (by decide) (by decide)
  intro f mem
  rw [← sevenThreeLongSliceSubbatchWithTracePrefilter_eq]
  have cases : f = -2 ∨ f = -1 ∨ f = 1 ∨ f = 2 := by simpa using mem
  rcases cases with rfl | rfl | rfl | rfl
  · exact check_negTwo
  · exact check_negOne
  · exact check_one
  · exact check_two

end Jones.TL₄.FoldKernelTransfer
