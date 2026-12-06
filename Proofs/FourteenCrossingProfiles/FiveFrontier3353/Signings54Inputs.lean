import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings54Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 3, 2, 1]

theorem order_eq : kept[54]! = order := by decide +kernel

def codes : List Nat :=
  [9563718448297, 9563766270616, 9563766271426, 9563766277906, 9592047442243, 11823154681096,
   11823154740145, 11823202569754, 11851483675042, 11851483734091, 12105584211016, 12105584217496,
   12105584270065, 12105584275816, 12105632040625, 12105632098945, 12133913204962, 12133913211442,
   12133913264011, 12133913269762]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings54Inputs
