import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings320Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 1, 1, 1, 2, 3, 2]

theorem order_eq : kept[320]! = order := by decide +kernel

def codes : List Nat :=
  [14858942594869, 14890318281100, 14890318287661, 15141372072301, 17396891178229, 17400808364230,
   17679320655661]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings320Inputs
