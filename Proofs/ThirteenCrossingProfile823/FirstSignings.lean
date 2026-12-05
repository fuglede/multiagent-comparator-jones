import Proofs.ThirteenCrossingProfile823.Orders

namespace Jones.ThirteenCrossing.Profile823

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem checkFirstSignings :
    (firstOrders.all fun r => (signedCandidates 3 r []).all (fun _ => false)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.Profile823
