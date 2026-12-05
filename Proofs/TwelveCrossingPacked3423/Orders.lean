import Proofs.TwelveCrossingPacked3423.Data

namespace Jones.TwelveCrossing.PackedProfiles.P3423

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def firsts3423 : List (List Bool) := [[false, true, true, true, false, true, false], [false, true, true, false, true, true, false], [false, true, false, true, true, true, false], [false, true, true, true, false, false, true], [false, true, true, false, true, false, true], [false, true, false, true, true, false, true], [false, false, true, true, true, false, true], [false, true, true, false, false, true, true], [false, true, false, true, false, true, true], [false, false, true, true, false, true, true], [false, true, false, false, true, true, true], [false, false, true, false, true, true, true]]

private theorem firstsChecked3423 :
    initialTraces profile3423 = firsts3423 := by
  decide +kernel

private def seconds3423 : List (List Bool) := [[true, false, true, false, false, false], [true, false, false, true, false, false], [false, true, false, true, false, false], [true, false, false, false, true, false], [false, true, false, false, true, false], [false, false, true, false, true, false], [false, true, false, false, false, true], [false, false, true, false, false, true], [false, false, false, true, false, true]]

private theorem secondsChecked3423 :
    secondTraces profile3423 = seconds3423 := by
  decide +kernel

private def thirds3423 : List (List Bool) := [[true, true, false, true, false], [true, false, true, true, false], [true, false, true, false, true], [false, true, true, false, true], [false, true, false, true, true]]

private theorem thirdsChecked3423 :
    thirdTraces profile3423 = thirds3423 := by
  decide +kernel

private theorem traceBlock3423 :
    ordersForTraceBlock profile3423 firsts3423 seconds3423 thirds3423 = entries3423.map Prod.fst := by
  decide +kernel

theorem orders3423 : ordersFor profile3423 = entries3423.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile3423 (by decide +kernel), firstsChecked3423,
    secondsChecked3423, thirdsChecked3423]
  exact traceBlock3423

end Jones.TwelveCrossing.PackedProfiles.P3423
