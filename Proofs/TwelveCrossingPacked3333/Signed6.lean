import Proofs.TwelveCrossingPacked3333.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem batch5_checked : CheckedSigningEntries (batch5.map Prod.fst) :=
  CheckedSigningEntries.of_signings (rows := batch5)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

end Jones.TwelveCrossing.PackedProfiles.P3333
