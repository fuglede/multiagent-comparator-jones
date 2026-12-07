import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings187Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[187]! = order := by decide +kernel

def codes : List Nat :=
  [9311175652402, 9562224122713, 9593600399353, 9593605181593, 9593605188883, 11818517479048,
   11818517951440, 11821655579104, 11821655638153, 11821660421122, 11849893755688, 11849894228080,
   11853036697762, 11853041473441, 11853041480731, 12100942704952, 12100946956480, 12104084584144,
   12104089898554, 12132323233120, 12132328015360, 12135466175194, 12135471009922]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 489 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings187Inputs
