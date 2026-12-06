import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings155Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 2, 1, 3, 2, 3, 2]

theorem order_eq : kept[155]! = order := by decide +kernel

def codes : List Nat :=
  [14900482982521, 14900483454184, 14900483513233, 14900870337400, 14900870396449, 14900870933722,
   15154970414104, 15155018243713, 15155357828032, 15155405598592, 17442349275952, 17442736165729,
   17442736696441, 17696836242352, 17697223597312, 17697271426921, 17697271485970]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings155Inputs
