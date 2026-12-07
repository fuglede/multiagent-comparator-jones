import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings8Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 3, 2, 2, 1, 3, 3, 2, 1]

theorem order_eq : kept[8]! = order := by decide +kernel

def codes : List Nat :=
  [9283273430608, 9283273961320, 9283660850368, 9318093444928, 9318141274537, 9318480864688,
   9566090386768, 9566090919019, 9600910401088, 9600910933339, 11825139258127, 11825139790378,
   11825527210867, 11859959272447, 11859959804698, 11860347225187, 12107568729808, 12107569326778,
   12107956150297, 12107956681009, 12107956746538, 12142388744128, 12142389341098, 12142776164617,
   12142776760858, 12142823994226]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings8Inputs
