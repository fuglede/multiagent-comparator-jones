import Proofs.TwelveCrossingPacked2442.Signed10First
import Proofs.TwelveCrossingPacked2442.Signed10Second

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem batch9_checked : CheckedSigningEntries (batch9.map Prod.fst) := by
  simpa only [← List.map_append, List.take_append_drop] using
    batch9_take_checked.append batch9_drop_checked

end Jones.TwelveCrossing.PackedProfiles.P2442
