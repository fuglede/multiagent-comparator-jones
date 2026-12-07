import Proofs.TwelveCrossingPacked5322.Data

namespace Jones.TwelveCrossing.PackedProfiles.P5322

open AdjacentProjection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private def firsts5322 : List (List Bool) := [[false, true, true, false, true, false, false, false], [false, true, false, true, true, false, false, false], [false, true, true, false, false, true, false, false], [false, true, false, true, false, true, false, false], [false, false, true, true, false, true, false, false], [false, true, false, false, true, true, false, false], [false, false, true, false, true, true, false, false], [false, true, true, false, false, false, true, false], [false, true, false, true, false, false, true, false], [false, false, true, true, false, false, true, false], [false, true, false, false, true, false, true, false], [false, false, true, false, true, false, true, false], [false, false, false, true, true, false, true, false], [false, true, false, false, false, true, true, false], [false, false, true, false, false, true, true, false], [false, false, false, true, false, true, true, false], [false, true, true, false, false, false, false, true], [false, true, false, true, false, false, false, true], [false, false, true, true, false, false, false, true], [false, true, false, false, true, false, false, true], [false, false, true, false, true, false, false, true], [false, false, false, true, true, false, false, true], [false, true, false, false, false, true, false, true], [false, false, true, false, false, true, false, true], [false, false, false, true, false, true, false, true], [false, false, false, false, true, true, false, true], [false, true, false, false, false, false, true, true], [false, false, true, false, false, false, true, true], [false, false, false, true, false, false, true, true], [false, false, false, false, true, false, true, true]]

private theorem firstsChecked5322 :
    initialTraces profile5322 = firsts5322 := by
  decide +kernel

private def seconds5322 : List (List Bool) := [[true, false, true, false, false], [true, false, false, true, false], [false, true, false, true, false], [false, true, false, false, true], [false, false, true, false, true]]

private theorem secondsChecked5322 :
    secondTraces profile5322 = seconds5322 := by
  decide +kernel

private def thirds5322 : List (List Bool) := [[true, false, true, false], [false, true, false, true]]

private theorem thirdsChecked5322 :
    thirdTraces profile5322 = thirds5322 := by
  decide +kernel

private theorem traceBlock5322 :
    ordersForTraceBlock profile5322 firsts5322 seconds5322 thirds5322 = entries5322.map Prod.fst := by
  decide +kernel

theorem orders5322 : ordersFor profile5322 = entries5322.map Prod.fst := by
  rw [ordersFor_eq_traceBlock profile5322 (by decide +kernel), firstsChecked5322,
    secondsChecked5322, thirdsChecked5322]
  exact traceBlock5322

end Jones.TwelveCrossing.PackedProfiles.P5322
