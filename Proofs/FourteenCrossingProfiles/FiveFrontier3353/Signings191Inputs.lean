import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings191Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 1, 2, 3, 2, 3, 2]

theorem order_eq : kept[191]! = order := by decide +kernel

def codes : List Nat :=
  [14901161278384, 14901161803264, 14901548698873, 14901548757193, 15155696539576, 15155697064456,
   15156036130456, 15156083960065, 17443027631593, 17443027689913, 17697515063176, 17697562892785,
   17697901958704, 17697902483584]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨10, 0, 0, 0, 4⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings191Inputs
