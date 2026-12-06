import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings3Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 1, 2, 1, 3, 2, 1, 0, 2, 1, 3, 2]

theorem order_eq : kept[3]! = order := by decide +kernel

def codes : List Nat :=
  [14798888463457, 14798888470018, 14802336991324, 14833718044372, 15081317468497, 15081317475058,
   15084765996364, 15084766527148, 15112699066765, 15116147049412, 15116147586757, 17340366877858,
   17340754291786, 17340754298347, 17344202813092, 17375583820213, 17622795882898, 17623183296826,
   17623183303387, 17626631818132, 17626632355477, 17654564836045, 17658012825253]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨1, 0, 0, 0, 11⟩,
  ⟨7, 0, 0, 1, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings3Inputs
