import Proofs.TwelveCrossingPacked2343.OrderBlocksFirstProjection
import Proofs.TwelveCrossingPacked2343.OrderBlocksSecondProjectionStart
import Proofs.TwelveCrossingPacked2343.OrderBlocksSecondProjectionEnd

namespace Jones.TwelveCrossing.PackedProfiles.P2343

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2343 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2343 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2343 = thirds := by
  decide +kernel

theorem orders2343 : ordersFor profile2343 = entries2343.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile2343 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_first, ordersForTraceBlock_append_second,
    ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock0_3, ordersBlock0_4, ordersBlock0_5,
    ordersBlock1_0, ordersBlock1_1, ordersBlock1_2, ordersBlock1_3, ordersBlock1_4, ordersBlock1_5,
    List.nil_append, List.append_nil]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2343
