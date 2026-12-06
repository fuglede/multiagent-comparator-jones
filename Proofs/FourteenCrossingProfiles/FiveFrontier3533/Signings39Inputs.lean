import Proofs.FourteenCrossingProfiles.FiveFrontier3533.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3533.Signings39Inputs

open ThirteenCrossing

def order : List Nat := kept[39]!

def codes : List Nat := (replayCodes.lookup order).getD []

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 963 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3533.Signings39Inputs
