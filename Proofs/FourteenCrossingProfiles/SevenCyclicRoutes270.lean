import Proofs.CyclicProjectionReplay

/-! Checked cyclic lowerings for seven-strand fourteen-crossing orders. -/

namespace Jones.FourteenCrossing.SevenCyclic

open AdjacentProjection

def routes270 : CyclicLoweringRoutes := [
  ([0, 1, 0, 2, 1, 3, 5, 4, 3, 3, 2, 5, 4, 3], [(6, true)]),
  ([0, 1, 0, 2, 1, 3, 4, 3, 3, 2, 5, 4, 3, 5], [(12, false), (10, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 3, 3, 4, 3, 2, 5, 4, 3, 5], [(12, false), (10, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 3, 5, 4, 3, 3, 2, 3, 5, 4], [(6, true)]),
  ([0, 1, 0, 2, 1, 3, 4, 3, 3, 2, 3, 5, 4, 5], [(13, false), (13, false), (12, false), (12, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 3, 3, 5, 4, 3, 2, 3, 5, 4], [(7, true)]),
  ([0, 1, 0, 2, 1, 3, 3, 4, 3, 2, 3, 5, 4, 5], [(13, false), (13, false), (12, false), (12, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 3, 3, 3, 2, 5, 4, 3, 5, 4], [(9, true)]),
  ([0, 1, 0, 2, 1, 4, 3, 2, 5, 4, 3, 3, 3, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 5, 4, 3, 2, 3, 5, 4, 3, 3], [(5, true)]),
  ([0, 1, 0, 2, 1, 4, 3, 2, 3, 5, 4, 3, 3, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 5, 4, 3, 2, 3, 3, 5, 4, 3], [(5, true)]),
  ([0, 1, 0, 2, 1, 4, 3, 2, 3, 3, 5, 4, 3, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 3, 5, 4, 3], [(7, true)]),
  ([0, 1, 0, 2, 1, 3, 2, 5, 4, 3, 3, 3, 5, 4], [(7, true)]),
  ([0, 1, 0, 2, 1, 3, 2, 3, 5, 4, 3, 3, 5, 4], [(8, true)]),
  ([0, 1, 0, 2, 1, 3, 2, 3, 3, 5, 4, 3, 5, 4], [(9, true)]),
  ([0, 1, 0, 3, 2, 1, 4, 5, 4, 3, 2, 3, 4, 5], [(3, true)]),
  ([0, 1, 0, 3, 2, 1, 4, 3, 2, 5, 4, 3, 4, 5], [(3, true)]),
  ([0, 1, 0, 3, 2, 1, 3, 2, 4, 5, 4, 3, 4, 5], [(3, true)]),
  ([0, 1, 0, 2, 1, 5, 4, 3, 4, 5, 4, 3, 2, 3], [(5, true)]),
  ([0, 1, 0, 2, 1, 4, 3, 4, 5, 4, 3, 2, 3, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 2, 4, 3, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 4, 3, 4, 3, 2, 5, 4, 3, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 3, 4, 5, 4, 3, 2, 4, 3, 5], [(12, false), (11, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 3, 5, 4, 3, 2, 4, 5, 4, 3], [(6, true)]),
  ([0, 1, 0, 2, 1, 3, 4, 3, 2, 4, 5, 4, 3, 5], [(12, false), (9, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 4, 3, 5, 4, 3, 2, 3, 4, 5], [(5, true)]),
  ([0, 1, 0, 2, 1, 3, 4, 5, 4, 3, 2, 3, 5, 4], [(13, false), (12, false), (12, false), (6, false), (4, false)]),
  ([0, 1, 0, 2, 1, 3, 4, 5, 4, 3, 2, 3, 4, 5], [(13, false), (13, false), (13, false), (13, false), (6, false), (4, false)])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem routes270_checked : checkCyclicLoweringRoutes 6 routes270 = true := by decide +kernel

end Jones.FourteenCrossing.SevenCyclic
