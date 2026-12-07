import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings124Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 1, 2, 3, 2]

theorem order_eq : kept[124]! = order := by decide +kernel

def codes : List Nat :=
  [14855155546384, 14858981928064, 14859029160784, 14886488782864, 14890362397264, 14890362987673,
   15172791933016, 17397021374713, 17400894989113, 17400894995674, 17400895579522, 17428402434322,
   17683324524865]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings124Inputs
