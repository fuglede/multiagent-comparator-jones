import Proofs.TwelveCrossingPacked3333.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem batch33_checked : CheckedSigningEntries (batch33.map Prod.fst) :=
  CheckedSigningEntries.of_signings (rows := batch33)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

end Jones.TwelveCrossing.PackedProfiles.P3333
