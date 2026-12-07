import Proofs.FourteenCrossingProfiles.Seven322223ThirdReplays

namespace Jones.FourteenCrossing.Seven322223.Third

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checked12 : ((List.range' 12 4).all check) = true := by decide +kernel

end Jones.FourteenCrossing.Seven322223.Third
