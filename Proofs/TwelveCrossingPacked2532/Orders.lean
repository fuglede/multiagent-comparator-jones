import Proofs.TwelveCrossingPacked2532.OrderBlock1
import Proofs.TwelveCrossingPacked2532.OrderBlock2_1
import Proofs.TwelveCrossingPacked2532.OrderBlock2_2
import Proofs.TwelveCrossingPacked2532.OrderBlock2_3
import Proofs.TwelveCrossingPacked2532.OrderBlock3
import Proofs.TwelveCrossingPacked2532.OrderBlock4_1
import Proofs.TwelveCrossingPacked2532.OrderBlock4_2
import Proofs.TwelveCrossingPacked2532.OrderBlock4_3

namespace Jones.TwelveCrossing.PackedProfiles.P2532

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2532 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2532 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2532 = thirds := by
  decide +kernel

theorem orders2532 : (ordersFor profile2532).filter (reversalMinimum 4) = entries2532.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile2532 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [ordersBlock0, ordersBlock2, List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append,
    ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock3_0, ordersBlock3_1, ordersBlock3_2]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2532
