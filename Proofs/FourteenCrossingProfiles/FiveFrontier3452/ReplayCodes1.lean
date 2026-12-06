import Proofs.FourteenCrossingFiveReplayCodeIndex
import Proofs.FourteenCrossingProfiles.FiveFrontier3452.ReplayInputs

namespace Jones.FourteenCrossing.FiveFrontier3452

def replayCodes1 : List (List Nat × List Nat) := [
  ([0, 1, 0, 2, 1, 1, 0, 3, 2, 2, 1, 2, 3, 2], [14859380261548, 14859380262268, 14859380262277,
    14887699624027, 14887700155459, 14887704406996, 14887704938428, 15141805015060, 15141805015780,
    15141805015789, 15141809798020, 15170129160508, 15170129691940, 15170133943477, 15170134474909,
    17401241306899, 17401246089868, 17401246089877, 17401246090606, 17683670843380, 17683670843389,
    17683670844118, 17683675626349])
]

private def indices : List Nat :=
  [2489, 66, 67, 68, 69, 70, 71, 2490, 72, 73, 74, 75, 76, 77, 78, 79, 80, 2491, 2492, 81, 2493,
   2494, 82]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes1_checked : FiveBandCases.checkCodes paths replayCodes1 = true := by
  apply FiveBandCases.checkCodes_of_code_indices (indices := indices)
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452
