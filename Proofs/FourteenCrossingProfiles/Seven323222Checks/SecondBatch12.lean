import Proofs.FourteenCrossingProfiles.Seven323222SecondInputs

namespace Jones.FourteenCrossing.Seven323222.Second

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBatch12 : ((List.range' 12 4).all checkBatch) = true := by decide +kernel

end Jones.FourteenCrossing.Seven323222.Second
