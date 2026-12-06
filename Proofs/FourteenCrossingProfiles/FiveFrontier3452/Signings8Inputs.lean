import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings8Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 1, 2, 1, 0, 3, 2, 2, 2, 1, 3, 2]

theorem order_eq : kept[8]! = order := by decide +kernel

def codes : List Nat :=
  [14804016875668, 14804017407109, 15113915535214, 17345883235438, 17377263697996, 17377264229437,
   17655781304494, 17655781362886]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨1, 0, 0, 0, 11⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings8Inputs
