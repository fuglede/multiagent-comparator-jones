import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings205Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 0, 2, 3, 2, 1, 1, 1, 2, 3]

theorem order_eq : kept[205]! = order := by decide +kernel

def codes : List Nat :=
  [19346481058393, 19346485841362, 19346524105114, 19593698843746, 19593698902786, 19593703101106,
   19593703160146, 19628910535915, 19628910594955, 21853139392954, 21853139451994, 21888346886722,
   21888351669691, 22135564146466, 22135564205506]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨3, 0, 0, 1, 10⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings205Inputs
