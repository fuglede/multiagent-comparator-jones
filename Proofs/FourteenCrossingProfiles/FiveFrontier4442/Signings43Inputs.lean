import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings43Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 1, 0, 3, 2, 1, 3, 2, 1]

theorem order_eq : kept[43]! = order := by decide +kernel

def codes : List Nat :=
  [9270506091943, 9556421880736, 9556427129536, 9583972248736, 9587459033137, 11812371919543,
   11843408540584, 11843408606113, 11843413389082, 12125842859224, 12129329643625, 12129329643706]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 500 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings43Inputs
