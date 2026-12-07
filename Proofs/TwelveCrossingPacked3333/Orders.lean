import Proofs.TwelveCrossingPacked3333.OrderBlock1_1
import Proofs.TwelveCrossingPacked3333.OrderBlock1_2
import Proofs.TwelveCrossingPacked3333.OrderBlock1_3
import Proofs.TwelveCrossingPacked3333.OrderBlock2_1
import Proofs.TwelveCrossingPacked3333.OrderBlock2_2
import Proofs.TwelveCrossingPacked3333.OrderBlock2_3
import Proofs.TwelveCrossingPacked3333.OrderBlock3_1
import Proofs.TwelveCrossingPacked3333.OrderBlock3_2
import Proofs.TwelveCrossingPacked3333.OrderBlock3_3

namespace Jones.TwelveCrossing.PackedProfiles.P3333

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTracesWithMaximalRun profile3333 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3333 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3333 = thirds := by
  decide +kernel

theorem orders3333 : (ordersFor profile3333).filter (reversalMinimum 4) = entries3333.map Prod.fst := by
  rw [ordersFor_eq_traceBlock_maximalRun profile3333 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append, List.append_nil,
    ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock2_0, ordersBlock2_1, ordersBlock2_2]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3333
