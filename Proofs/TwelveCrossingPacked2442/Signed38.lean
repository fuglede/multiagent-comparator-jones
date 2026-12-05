import Proofs.TwelveCrossingPacked2442.Data

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem batch37_checked : CheckedSigningEntries (batch37.map Prod.fst) :=
  CheckedSigningEntries.of_signings (rows := batch37)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)

end Jones.TwelveCrossing.PackedProfiles.P2442
