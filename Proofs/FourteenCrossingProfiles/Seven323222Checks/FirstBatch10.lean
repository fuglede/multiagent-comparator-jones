import Proofs.FourteenCrossingProfiles.Seven323222FirstInputs

namespace Jones.FourteenCrossing.Seven323222.First

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkBatch10 : ((List.range' 10 1).all checkBatch) = true := by decide +kernel

end Jones.FourteenCrossing.Seven323222.First
