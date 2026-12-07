import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings123Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 1, 2, 3, 2, 1, 0, 2, 1, 3, 2, 1]

theorem order_eq : kept[123]! = order := by decide +kernel

def codes : List Nat :=
  [9269918437834, 9273362175514, 9301299438394, 9304743176074, 9552347967754, 9555791705434,
   9556217927677, 9583728968314, 9587172705994, 9587598928237, 11815611172804, 11815654218715,
   11843165324962, 11846992173364, 11847035219275, 12094213737034, 12094213743595, 12094213801834,
   12094596911746, 12098040702724, 12098083748635, 12125594802394, 12129421703284, 12129464749195]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨6, 0, 0, 1, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings123Inputs
