import Proofs.ThirteenCrossingProfile832.Orders

namespace Jones.ThirteenCrossing.Profile832

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkSignings1 :
    (orders1.all fun r => (signedCandidates 3 r []).all (checkShortening 4 3)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile832
