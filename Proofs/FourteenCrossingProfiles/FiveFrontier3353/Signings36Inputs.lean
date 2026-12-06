import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings36Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2, 3, 2, 1]

theorem order_eq : kept[36]! = order := by decide +kernel

def codes : List Nat :=
  [9281019707344, 9281019707425, 9281024489665, 9312405550003, 9594792504784, 9594792505594,
   9594792512155, 9594835085674, 11822885534944, 11822885535754, 11822890318723, 11850349816144,
   11850354599113, 11854266595282, 11854271377522, 12105315065674, 12105319848643, 12132779346064,
   12132784128952, 12132784129033, 12136653550873, 12136653557434, 12136658333113, 12136658339674]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 0, 0, 1, 9⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings36Inputs
