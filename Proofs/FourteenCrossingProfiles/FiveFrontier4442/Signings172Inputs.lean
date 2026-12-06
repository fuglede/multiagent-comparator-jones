import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings172Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 3, 2, 1]

theorem order_eq : kept[172]! = order := by decide +kernel

def codes : List Nat :=
  [9556276235041, 9587656763209, 9587657242162, 9587657293921, 9587657301211, 11811876592312,
   11812225217608, 11815362845272, 11815363317664, 11815711942960, 11815712533450, 11843257120480,
   11843257651192, 11846743845832, 11847093061618, 12094306069744, 12098141479441, 12098142010882,
   12125686597912, 12129522539050, 12129523063201, 12129523070491, 12129523122250]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 489 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings172Inputs
