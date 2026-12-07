import Proofs.TwelveCrossingPacked5232.Traces

namespace Jones.TwelveCrossing.PackedProfiles.P5232

set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem ordersBlock9_0 :
    ordersForTraceBlock profile5232 [first9] seconds0 thirds = [[0, 0, 0, 0, 3, 2, 3, 2, 1, 0, 2, 1], [0, 0, 0, 0, 2, 3, 2, 1, 0, 3, 2, 1], [0, 0, 0, 0, 2, 3, 2, 1, 0, 2, 1, 3], [0, 0, 0, 0, 3, 2, 1, 0, 2, 3, 2, 1], [0, 0, 0, 0, 2, 1, 0, 3, 2, 3, 2, 1], [0, 0, 0, 0, 2, 1, 0, 2, 3, 2, 1, 3], [0, 0, 0, 0, 2, 1, 0, 3, 2, 1, 2, 3], [0, 0, 0, 0, 2, 1, 0, 2, 1, 3, 2, 3], [0, 0, 0, 0, 1, 0, 3, 2, 3, 2, 1, 2], [0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 2], [0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 2, 3], [0, 0, 0, 0, 1, 0, 3, 2, 1, 2, 3, 2], [0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 2], [0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 3]] := by
  decide +kernel

end Jones.TwelveCrossing.PackedProfiles.P5232
