import Proofs.FourStrandSquaredSevenTwoLongSlices
import Proofs.FourStrandSquaredSevenTwoLongFirstEarlyBatches
import Proofs.FourStrandSquaredSevenTwoLongFirstLateBatches
import Proofs.FourStrandSquaredSevenTwoLongSecondBatches
import Proofs.FourStrandSquaredSevenTwoLongFinalBatches

/-! Assemble the kernel-checked certificate for two longer runs. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- All twelve representative slices of the two-long-run certificate pass. -/
theorem sevenTwoLongCertificate_checked : sevenTwoLongCertificate = true := by
  simp only [sevenTwoLongCertificate_eq,sevenTwoLongSlice_first_two,sevenTwoLongSlice_0_2,
    sevenTwoLongSlice_0_3,sevenTwoLongSlice_0_4,sevenTwoLongSlice_first_sixth,
    sevenTwoLongSlice_0_6,sevenTwoLongSlice_1_2,sevenTwoLongSlice_1_3,sevenTwoLongSlice_1_4,
    sevenTwoLongSlice_second_seventh,sevenTwoLongSlice_third_fourth,sevenTwoLongSlice_2_6,Bool.and_true]

end Jones.TL₄.FoldKernelTransfer
