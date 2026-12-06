import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The two packed bands force equal signs on the first and third single squares. -/
theorem sevenFiveLongPairSurvivors_zero_two_sameSign :
    (sevenFiveLongPairSurvivors 0 2).all (fun w => w[0]! == w[2]!) = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
