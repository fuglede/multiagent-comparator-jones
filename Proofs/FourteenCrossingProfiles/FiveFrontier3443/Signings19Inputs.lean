import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings19Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 1, 0, 3, 2, 1, 3, 2, 2, 1, 3]

theorem order_eq : kept[19]! = order := by decide +kernel

def codes : List Nat :=
  [18817988487454, 18852473162503, 18852856330654, 18852856330735, 19100374983694, 19134859658743,
   19135242826975, 19135242827056, 19135285867216, 21394295885062, 21394295891542, 21394338931783,
   21642240805462, 21676725428023, 21676768474744]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 1, 1, 2, 9⟩,
  ⟨6, 0, 0, 1, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings19Inputs
