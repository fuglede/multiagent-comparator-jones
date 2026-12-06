import Proofs.FourteenCrossingProfiles.Seven323222FirstInputs

namespace Jones.FourteenCrossing.Seven323222.First

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checkReplay11 : ((List.range' 11 3).all checkReplay) = true := by decide +kernel

end Jones.FourteenCrossing.Seven323222.First
