import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings22Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 1, 0, 3, 2, 2, 1, 2, 3, 2]

theorem order_eq : kept[22]! = order := by decide +kernel

def codes : List Nat :=
  [14859380261548, 14859380262268, 14859380262277, 14887699624027, 14887700155459, 14887704406996,
   14887704938428, 15141805015060, 15141805015780, 15141805015789, 15141809798020, 15170129160508,
   15170129691940, 15170133943477, 15170134474909, 17401241306899, 17401246089868, 17401246089877,
   17401246090606, 17683670843380, 17683670843389, 17683670844118, 17683675626349]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings22Inputs
