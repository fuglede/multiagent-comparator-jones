import Proofs.TwelveCrossingPacked4233.Data

namespace Jones.TwelveCrossing.PackedProfiles.P4233

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def firsts4233 : List (List Bool) := [[false, true, false, true, false, false], [false, true, false, false, true, false], [false, false, true, false, true, false], [false, true, false, false, false, true], [false, false, true, false, false, true], [false, false, false, true, false, true]]

private theorem firstsChecked4233 :
    initialTraces profile4233 = firsts4233 := by
  decide +kernel

private def seconds4233 : List (List Bool) := [[true, true, false, true, false], [true, false, true, true, false], [true, false, true, false, true], [false, true, true, false, true], [false, true, false, true, true]]

private theorem secondsChecked4233 :
    secondTraces profile4233 = seconds4233 := by
  decide +kernel

private def thirds4233 : List (List Bool) := [[true, true, false, true, false, false], [true, false, true, true, false, false], [true, true, false, false, true, false], [true, false, true, false, true, false], [false, true, true, false, true, false], [true, false, false, true, true, false], [false, true, false, true, true, false], [true, false, true, false, false, true], [false, true, true, false, false, true], [true, false, false, true, false, true], [false, true, false, true, false, true], [false, false, true, true, false, true], [false, true, false, false, true, true], [false, false, true, false, true, true]]

private theorem thirdsChecked4233 :
    thirdTraces profile4233 = thirds4233 := by
  decide +kernel

private theorem traceBlock4233 :
    ordersForTraceBlock profile4233 firsts4233 seconds4233 thirds4233 = entries4233.map Prod.fst := by
  decide +kernel

theorem orders4233 : ordersFor profile4233 = entries4233.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile4233 (by decide +kernel), firstsChecked4233,
    secondsChecked4233, thirdsChecked4233]
  exact traceBlock4233

end Jones.TwelveCrossing.PackedProfiles.P4233
