import Proofs.FourteenCrossingProfiles.FiveFrontier4433.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4433.Signings100Inputs

open ThirteenCrossing

def order : List Nat := kept[100]!

def codes : List Nat := (replayCodes.lookup order).getD []

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 485 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4433.Signings100Inputs
