import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings125Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 1, 2, 3, 2]

theorem order_eq : kept[125]! = order := by decide +kernel

def codes : List Nat :=
  [14886501537448, 14886544584088, 14890371425200, 14890371431761, 14890375735696, 14890375742257,
   15172800967513, 17397029346328, 17397029352808, 17400856193920, 17400860504416, 17400899240641,
   17400903551137, 17683328776393]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 0, 0, 0, 9⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings125Inputs
