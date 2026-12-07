import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings499Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 1, 1, 3, 2]

theorem order_eq : kept[499]! = order := by decide +kernel

def codes : List Nat :=
  [14793077162017, 14793077162098, 14793425787394, 14827944940498, 14828293624843, 14828294097154,
   14828294103715, 14828294103796, 14828294156284, 15075506167057, 15075506167138, 15075506697850,
   15110373945538, 15110723102194, 15110723108755, 15110723108836, 15110723161324, 15110723692765,
   17334942983785, 17334942983866, 17370159394123, 17370159925483, 17370159925564, 17370159932044,
   17617371988825, 17617371988906, 17652588930523, 17652588930604, 17652588937084, 17652589461235,
   17652589462045]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨7, 0, 0, 0, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings499Inputs
