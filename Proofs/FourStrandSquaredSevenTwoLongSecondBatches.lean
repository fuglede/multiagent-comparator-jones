import Proofs.FourStrandSquaredSevenTwoLong

/-! Kernel checks grouped by a fixed signed exponent at a short run. -/

namespace Jones.TL₄.FoldKernelTransfer

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with longer runs at zero-based positions 1 and 2 passes. -/
theorem sevenTwoLongSlice_1_2 : sevenTwoLongSlice 1 2 = true := by
  apply sevenTwoLongSlice_of_batches 1 2 0 (by decide) (by decide)
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 850000 in
/-- The slice with longer runs at zero-based positions 1 and 3 passes. -/
theorem sevenTwoLongSlice_1_3 : sevenTwoLongSlice 1 3 = true := by
  apply sevenTwoLongSlice_of_batches 1 3 0 (by decide) (by decide)
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals decide +kernel

end Jones.TL₄.FoldKernelTransfer
