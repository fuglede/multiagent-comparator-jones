import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings12Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 0, 3, 2, 1, 1, 3, 2, 2, 3]

theorem order_eq : kept[12]! = order := by decide +kernel

def codes : List Nat :=
  [19391327770150, 19391758237270, 19391758237279, 19391758237999, 19701655774318, 19701655775047,
   19701655833358, 19701655834087, 19705138300630, 19705138359670, 19705138366150, 19705138366879,
   21930141473767, 21930141474496, 21930141532807, 21930141533536, 21933624065599, 21933624066328,
   22243521602647, 22243521603367, 22243521603376, 22243521661687, 22243521662416, 22243521662425]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 1, 1, 3, 9⟩,
  ⟨6, 0, 0, 2, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings12Inputs
