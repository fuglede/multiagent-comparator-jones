import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings5Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 3, 3, 2, 2, 1, 3, 2, 1]

theorem order_eq : kept[5]! = order := by decide +kernel

def codes : List Nat :=
  [9270068184640, 9270493337440, 9270498651769, 9273554968312, 9273980121112, 9301874396320,
   9555984504712, 9556409657512, 9587365565131, 9587790717931, 11811934012159, 11812359164959,
   11843315072578, 11843740225378, 11846801856979, 11847227009779, 12094363483840, 12094788636640,
   12097850268241, 12098275421041, 12098280735370, 12125744608978, 12126169761778, 12129231392650,
   12129656479921, 12129656545450]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings5Inputs
