import Proofs.TwelveCrossingPacked3522.OrderBlock1
import Proofs.TwelveCrossingPacked3522.OrderBlock2
import Proofs.TwelveCrossingPacked3522.OrderBlock3
import Proofs.TwelveCrossingPacked3522.OrderBlock4_1
import Proofs.TwelveCrossingPacked3522.OrderBlock5
import Proofs.TwelveCrossingPacked3522.OrderBlock6_1
import Proofs.TwelveCrossingPacked3522.OrderBlock7_1
import Proofs.TwelveCrossingPacked3522.OrderBlock8
import Proofs.TwelveCrossingPacked3522.OrderBlock9_1
import Proofs.TwelveCrossingPacked3522.OrderBlock10_1

namespace Jones.TwelveCrossing.PackedProfiles.P3522

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTracesWithMaximalRun profile3522 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3522 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3522 = thirds := by
  decide +kernel

theorem orders3522 : (ordersFor profile3522).filter (reversalMinimum 4) = entries3522.map Prod.fst := by
  rw [ordersFor_eq_traceBlock_maximalRun profile3522 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [ordersBlock0, ordersBlock1, ordersBlock2, ordersBlock4, ordersBlock7, List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append, List.append_nil,
    ordersBlock3_0, ordersBlock5_0, ordersBlock6_0, ordersBlock8_0, ordersBlock9_0]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3522
