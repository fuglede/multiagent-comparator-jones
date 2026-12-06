import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings18Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 1, 0, 3, 2, 1, 2, 3, 3, 2, 1]

theorem order_eq : kept[18]! = order := by decide +kernel

def codes : List Nat :=
  [9318824933734, 9318824985493, 9318824986222, 9319174083910, 9319174090390, 9566387210134,
   9566736366142, 9601254462925, 9601254522703, 9601255053334, 9601255053415, 11861039918719,
   11861040449431, 11861040509209, 12108252507022, 12108602200951, 12108602201680, 12108602201761,
   12143120881744, 12143469514249, 12143469985912]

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

end Jones.FourteenCrossing.FiveFrontier3443.Signings18Inputs
