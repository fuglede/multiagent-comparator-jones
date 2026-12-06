import Proofs.TwelveCrossingPacked2352.OrderBlock1_1
import Proofs.TwelveCrossingPacked2352.OrderBlock1_2
import Proofs.TwelveCrossingPacked2352.OrderBlock1_3
import Proofs.TwelveCrossingPacked2352.OrderBlock1_4
import Proofs.TwelveCrossingPacked2352.OrderBlock1_5
import Proofs.TwelveCrossingPacked2352.OrderBlock1_6
import Proofs.TwelveCrossingPacked2352.OrderBlock1_7
import Proofs.TwelveCrossingPacked2352.OrderBlock1_8
import Proofs.TwelveCrossingPacked2352.OrderBlock2_1
import Proofs.TwelveCrossingPacked2352.OrderBlock2_2
import Proofs.TwelveCrossingPacked2352.OrderBlock2_3
import Proofs.TwelveCrossingPacked2352.OrderBlock2_4
import Proofs.TwelveCrossingPacked2352.OrderBlock2_5
import Proofs.TwelveCrossingPacked2352.OrderBlock2_6
import Proofs.TwelveCrossingPacked2352.OrderBlock2_7
import Proofs.TwelveCrossingPacked2352.OrderBlock2_8

namespace Jones.TwelveCrossing.PackedProfiles.P2352

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2352 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2352 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2352 = thirds := by
  decide +kernel

theorem orders2352 : (ordersFor profile2352).filter (reversalMinimum 4) = entries2352.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile2352 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  simp only [ordersForTraceBlock_append_first, List.filter_append]
  try simp only [List.nil_append, List.append_nil]
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append, List.nil_append, List.append_nil,
    ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock0_3, ordersBlock0_4, ordersBlock0_5, ordersBlock0_6, ordersBlock0_7, ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock1_3, ordersBlock1_4, ordersBlock1_5, ordersBlock1_6, ordersBlock1_7]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2352
