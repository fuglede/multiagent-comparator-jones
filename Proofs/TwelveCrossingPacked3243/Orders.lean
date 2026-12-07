import Proofs.TwelveCrossingPacked3243.OrderBlock1_1
import Proofs.TwelveCrossingPacked3243.OrderBlock1_2
import Proofs.TwelveCrossingPacked3243.OrderBlock1_3

namespace Jones.TwelveCrossing.PackedProfiles.P3243

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem firstsChecked : initialTracesWithMaximalRun profile3243 = firsts := by
  decide +kernel

private theorem secondsChecked : secondTraces profile3243 = seconds := by
  decide +kernel

private theorem thirdsChecked : thirdTraces profile3243 = thirds := by
  decide +kernel

theorem orders3243 : (ordersFor profile3243).filter (reversalMinimum 4) = entries3243.map Prod.fst := by
  rw [ordersFor_eq_traceBlock_maximalRun profile3243 (by decide +kernel), firstsChecked,
    secondsChecked, thirdsChecked]
  unfold firsts
  unfold seconds
  simp only [ordersForTraceBlock_append_second, List.filter_append,
    ordersBlock0_0, ordersBlock0_1, ordersBlock0_2]
  rfl

end Jones.TwelveCrossing.PackedProfiles.P3243
