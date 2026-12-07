import Proofs.FourStrandSquaredSevenTwoLong

/-! Kernel checks grouped by a fixed signed exponent at a short run. -/

namespace Jones.TL₄.FoldKernelTransfer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with longer runs at zero-based positions 0 and 4 passes. -/
theorem sevenTwoLongSlice_0_4 : sevenTwoLongSlice 0 4 = true := by
  apply sevenTwoLongSlice_of_batches 0 4 1 (by decide) (by decide)
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with longer runs at zero-based positions 0 and 6 passes. -/
theorem sevenTwoLongSlice_0_6 : sevenTwoLongSlice 0 6 = true := by
  apply sevenTwoLongSlice_of_batches 0 6 1 (by decide) (by decide)
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end Jones.TL₄.FoldKernelTransfer
