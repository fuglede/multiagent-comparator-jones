import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings15Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 1, 1, 0, 3, 2, 1, 2, 3, 2]

theorem order_eq : kept[15]! = order := by decide +kernel

def codes : List Nat :=
  [14859438720049, 14859481767499, 14859481767508, 14887763462467, 15141868257259, 15141868257268,
   15170149952227, 17401304548378, 17401347595099, 17401347595108, 17683734084859, 17683734084868,
   17683777131580, 17712053447347, 17712058230307]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨9, 0, 0, 0, 5⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings15Inputs
