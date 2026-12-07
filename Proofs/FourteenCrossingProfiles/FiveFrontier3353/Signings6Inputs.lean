import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings6Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 3, 2, 1, 3, 2, 1]

theorem order_eq : kept[6]! = order := by decide +kernel

def codes : List Nat :=
  [9274017971440, 9274017972250, 9556442194321, 9556447508650, 9587484135523, 11812391701768,
   11812397016097, 11815878486169, 11815883799769, 11843433642970, 11846920427371, 12094821231688,
   12094821238168, 12098308016089, 12098308021840, 12098313330418, 12125863172890, 12125863179370,
   12129349957291, 12129349963042]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨8, 0, 0, 1, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings6Inputs
