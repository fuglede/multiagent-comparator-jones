import Proofs.TwelveCrossingPacked3342.OrderBlock1
import Proofs.TwelveCrossingPacked3342.OrderBlock2
import Proofs.TwelveCrossingPacked3342.OrderBlock3
import Proofs.TwelveCrossingPacked3342.OrderBlock4_1
import Proofs.TwelveCrossingPacked3342.OrderBlock4_2
import Proofs.TwelveCrossingPacked3342.OrderBlock4_3
import Proofs.TwelveCrossingPacked3342.OrderBlock4_4
import Proofs.TwelveCrossingPacked3342.OrderBlock5_1
import Proofs.TwelveCrossingPacked3342.OrderBlock5_2
import Proofs.TwelveCrossingPacked3342.OrderBlock5_3
import Proofs.TwelveCrossingPacked3342.OrderBlock5_4
import Proofs.TwelveCrossingPacked3342.OrderBlock6
import Proofs.TwelveCrossingPacked3342.OrderBlock7_1
import Proofs.TwelveCrossingPacked3342.OrderBlock7_2
import Proofs.TwelveCrossingPacked3342.OrderBlock7_3
import Proofs.TwelveCrossingPacked3342.OrderBlock7_4

namespace Jones.TwelveCrossing.PackedProfiles.P3342

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile3342 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3342 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3342 = thirds := by
  decide +kernel

theorem orders3342 : (ordersFor profile3342).filter (reversalMinimum 4) = entries3342.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile3342 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [ordersBlock0, ordersBlock1, ordersBlock2, ordersBlock5, List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append, List.append_nil,
    ordersBlock3_0, ordersBlock3_1, ordersBlock3_2, ordersBlock3_3, ordersBlock4_0, ordersBlock4_1, ordersBlock4_2, ordersBlock4_3, ordersBlock6_0, ordersBlock6_1, ordersBlock6_2, ordersBlock6_3]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3342
