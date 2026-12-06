import Proofs.FourStrandSquaredSevenFiveLong

namespace Jones.TL₄.FoldKernelTransfer

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- The two packed bands force equal signs on the second and fourth single squares. -/
theorem sevenFiveLongPairSurvivors_one_three_sameSign :
    (sevenFiveLongPairSurvivors 1 3).all (fun w => w[1]! == w[3]!) = true := by
  decide +kernel

end Jones.TL₄.FoldKernelTransfer
