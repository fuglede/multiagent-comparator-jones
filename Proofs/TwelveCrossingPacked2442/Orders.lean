import Proofs.TwelveCrossingPacked2442.OrderBlock1_1
import Proofs.TwelveCrossingPacked2442.OrderBlock1_2
import Proofs.TwelveCrossingPacked2442.OrderBlock1_3
import Proofs.TwelveCrossingPacked2442.OrderBlock1_4
import Proofs.TwelveCrossingPacked2442.OrderBlock1_5
import Proofs.TwelveCrossingPacked2442.OrderBlock1_6
import Proofs.TwelveCrossingPacked2442.OrderBlock1_7
import Proofs.TwelveCrossingPacked2442.OrderBlock2_1
import Proofs.TwelveCrossingPacked2442.OrderBlock2_2
import Proofs.TwelveCrossingPacked2442.OrderBlock2_3
import Proofs.TwelveCrossingPacked2442.OrderBlock2_4
import Proofs.TwelveCrossingPacked2442.OrderBlock2_5
import Proofs.TwelveCrossingPacked2442.OrderBlock2_6
import Proofs.TwelveCrossingPacked2442.OrderBlock2_7
import Proofs.TwelveCrossingPacked2442.OrderBlock3_1
import Proofs.TwelveCrossingPacked2442.OrderBlock3_2
import Proofs.TwelveCrossingPacked2442.OrderBlock3_3
import Proofs.TwelveCrossingPacked2442.OrderBlock3_4
import Proofs.TwelveCrossingPacked2442.OrderBlock3_5
import Proofs.TwelveCrossingPacked2442.OrderBlock3_6
import Proofs.TwelveCrossingPacked2442.OrderBlock3_7

namespace Jones.TwelveCrossing.PackedProfiles.P2442

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTracesWithMaximalRun profile2442 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2442 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2442 = thirds := by
  decide +kernel

theorem orders2442 : (ordersFor profile2442).filter (reversalMinimum 4) = entries2442.map Prod.fst := by
  rw [ordersFor_eq_traceBlock_maximalRun profile2442 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append, List.append_nil,
    ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock0_3, ordersBlock0_4, ordersBlock0_5, ordersBlock0_6, ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock1_3, ordersBlock1_4, ordersBlock1_5, ordersBlock1_6, ordersBlock2_0, ordersBlock2_1, ordersBlock2_2, ordersBlock2_3, ordersBlock2_4, ordersBlock2_5, ordersBlock2_6]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2442
