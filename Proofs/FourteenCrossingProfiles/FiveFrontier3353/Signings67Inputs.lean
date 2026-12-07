import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings67Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 3, 3, 2, 1, 1, 2]

theorem order_eq : kept[67]! = order := by decide +kernel

def codes : List Nat :=
  [13674727247752, 13674727306720, 13675152400552, 13985051052880, 13985051118490, 13985476205680,
   13985476211512, 13985476271290, 13988532588400, 13988537896330, 13988962989352, 13988963049130,
   16213106350729, 16216593128569, 16526911632409, 16526916946738, 16530398410249, 16530403724578]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings67Inputs
