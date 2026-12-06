import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings81Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 1, 0, 3, 2, 1, 2, 3, 2, 2, 1]

theorem order_eq : kept[81]! = order := by decide +kernel

def codes : List Nat :=
  [9535005618355, 9535005619084, 9535006090747, 9535006150525, 9535354716043, 9538492343707,
   9538492403485, 9538492934926, 11766897329653, 11766897330382, 11766897330463, 12076871447413,
   12076871978854, 12077220550852, 12077221075732, 12077221082293, 12077221142071, 12080358231814,
   12080358763255, 12080358769735, 12080707328692, 12080707335253, 12080707395031, 12080707866694]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings81Inputs
