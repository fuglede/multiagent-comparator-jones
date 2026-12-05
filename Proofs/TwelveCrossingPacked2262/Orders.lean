import Proofs.TwelveCrossingPacked2262.OrderBlocks1
import Proofs.TwelveCrossingPacked2262.OrderBlocks2
import Proofs.TwelveCrossingPacked2262.OrderBlocks3

namespace Jones.TwelveCrossing.PackedProfiles.P2262

set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem firstsChecked : initialTraces profile2262 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile2262 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile2262 = thirds := by
  decide +kernel

theorem orders2262 : ordersFor profile2262 = entries2262.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile2262 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts seconds
  simp only [ordersForTraceBlock_append_second,
    ordersBlock0_0, ordersBlock0_1, ordersBlock0_2, ordersBlock0_3, List.nil_append]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P2262
