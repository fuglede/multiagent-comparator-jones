import Proofs.FourteenCrossingFiveReplayCodeIndex
import Proofs.FourteenCrossingProfiles.FiveFrontier3542.ReplayInputs

namespace Jones.FourteenCrossing.FiveFrontier3542

def replayCodes20 : List (List Nat × List Nat) := [
  ([0, 0, 1, 0, 1, 2, 1, 1, 2, 1, 3, 2, 3, 2], [15155394543307, 15155394602356, 17442719795953]),
  ([0, 0, 1, 0, 1, 1, 2, 1, 3, 2, 1, 2, 3, 2], [15170203560115]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 1, 3, 2, 3, 2, 2], [14393252302156]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 1, 2, 3, 2, 3, 2], [14901547982995, 15155695824508, 17443026390835]),
  ([0, 0, 1, 0, 2, 1, 1, 1, 1, 2, 2, 3, 2, 3], [22017687525676]),
  ([0, 0, 1, 0, 1, 1, 1, 2, 1, 3, 2, 3, 2, 2], [14393214031114])
]

private def positions : List (Nat × Nat) :=
  [(1579, 15155394543307), (1, 15155394602356), (1, 17442719795953), (1, 15170203560115),
   (1, 14393252302156), (1, 14901547982995), (1, 15155695824508), (1, 17443026390835),
   (1, 22017687525676), (1, 14393214031114)]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes20_checked : FiveBandCases.checkCodes paths replayCodes20 = true := by
  apply FiveBandCases.checkCodes_of_code_offsets (positions := positions)
  · decide +kernel
  · decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542
