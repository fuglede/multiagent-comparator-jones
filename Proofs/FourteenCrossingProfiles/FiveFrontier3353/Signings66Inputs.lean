import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings66Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 3, 2, 2, 3, 2, 1, 1, 2]

theorem order_eq : kept[66]! = order := by decide +kernel

def codes : List Nat :=
  [13674637493272, 13674684732472, 13675072152880, 13984961298400, 13984961304232, 13985008537600,
   13985348725450, 13985395964650, 13988448082072, 13988834919280, 13988835503290, 13988882742490,
   16213451196889, 16216937974729, 16527213963289, 16527261792898, 16530700741129, 16530748570738]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings66Inputs
