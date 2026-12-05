import Proofs.TwelveCrossingPacked2253.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P2253

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock0_4 :
    ordersForTraceBlock profile2253 [first0] seconds4 thirds =  [
    [0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 3],
    [0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 2, 3],
    [0, 1, 0, 3, 2, 1, 2, 3, 2, 2, 3, 2],
    [0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 3],
    [0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 2, 3]
  ] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P2253
