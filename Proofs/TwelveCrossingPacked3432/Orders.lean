import Proofs.TwelveCrossingPacked3432.OrderBlock1
import Proofs.TwelveCrossingPacked3432.OrderBlock2_1
import Proofs.TwelveCrossingPacked3432.OrderBlock2_2
import Proofs.TwelveCrossingPacked3432.OrderBlock3_1
import Proofs.TwelveCrossingPacked3432.OrderBlock3_2
import Proofs.TwelveCrossingPacked3432.OrderBlock4_1
import Proofs.TwelveCrossingPacked3432.OrderBlock4_2
import Proofs.TwelveCrossingPacked3432.OrderBlock5_1
import Proofs.TwelveCrossingPacked3432.OrderBlock5_2
import Proofs.TwelveCrossingPacked3432.OrderBlock6_1
import Proofs.TwelveCrossingPacked3432.OrderBlock6_2

namespace Jones.TwelveCrossing.PackedProfiles.P3432

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTracesWithMaximalRun profile3432 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3432 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3432 = thirds := by
  decide +kernel

theorem orders3432 : (ordersFor profile3432).filter (reversalMinimum 4) = entries3432.map Prod.fst := by
  rw [ordersFor_eq_traceBlock_maximalRun profile3432 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [ordersBlock0, List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append, List.append_nil,
    ordersBlock1_0, ordersBlock1_1, ordersBlock2_0, ordersBlock2_1, ordersBlock3_0, ordersBlock3_1, ordersBlock4_0, ordersBlock4_1, ordersBlock5_0, ordersBlock5_1]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3432
