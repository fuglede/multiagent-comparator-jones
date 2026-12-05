import Proofs.TwelveCrossingPacked3243.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3243

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem batch19_checked : CheckedSigningEntries (batch19.map Prod.fst) :=
  CheckedSigningEntries.of_signings (rows := batch19)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

end Jones.TwelveCrossing.PackedProfiles.P3243
