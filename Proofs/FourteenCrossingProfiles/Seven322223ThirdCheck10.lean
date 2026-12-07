import Proofs.FourteenCrossingProfiles.Seven322223ThirdReplays

namespace Jones.FourteenCrossing.Seven322223.Third

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checked10 : ((List.range' 10 2).all check) = true := by decide +kernel

end Jones.FourteenCrossing.Seven322223.Third
