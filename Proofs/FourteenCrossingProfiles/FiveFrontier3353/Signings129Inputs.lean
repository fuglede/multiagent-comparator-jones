import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings129Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 3, 2, 1, 1, 2, 3, 3, 2]

theorem order_eq : kept[129]! = order := by decide +kernel

def codes : List Nat :=
  [14925187135504, 14928673919905, 14928674450617, 14928678702874, 15238567264384, 15239002448872,
   15242054048785, 15242484515914, 17467057681192, 17467058211904, 17780437810072, 17780868277201,
   17783919877114]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings129Inputs
