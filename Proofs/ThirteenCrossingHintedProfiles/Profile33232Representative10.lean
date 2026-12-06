import Proofs.ThirteenCrossingHintedProfiles.Profile33232RepresentativeCheck

namespace Jones.ThirteenCrossing.HintedProfiles

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem representative33232_10_checked : checksRepresentative33232 pending33232[10]! = true := by
  decide +kernel

end Jones.ThirteenCrossing.HintedProfiles
