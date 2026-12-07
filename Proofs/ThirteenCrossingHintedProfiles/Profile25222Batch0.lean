import Proofs.ThirteenCrossingHintedProfiles.Table

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rows25222_0_covered :
    ((rows25222_0.map Prod.fst).all fun r =>
      (signedPackedCandidates6WithSlots r (profileLoweringHints 5 r)).all (fun _ => false)) = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
