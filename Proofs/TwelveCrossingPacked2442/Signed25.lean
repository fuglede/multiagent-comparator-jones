import Proofs.TwelveCrossingPacked2442.Signed25First
import Proofs.TwelveCrossingPacked2442.Signed25Second

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem batch24_checked : CheckedSigningEntries (batch24.map Prod.fst) := by
  simpa only [← List.map_append, List.take_append_drop] using
    batch24_take_checked.append batch24_drop_checked

end Jones.TwelveCrossing.PackedProfiles.P2442
