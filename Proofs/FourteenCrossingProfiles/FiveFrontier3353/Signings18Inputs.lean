import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings18Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 1, 3, 3, 2, 2, 1]

theorem order_eq : kept[18]! = order := by decide +kernel

def codes : List Nat :=
  [9221974486561, 9535779768241, 9535785082570, 11763797209120, 11763797268088, 11763840255841,
   11763840314080, 11767666099600, 11767709146321, 12077602549768, 12077607857698, 12077645595760,
   12077650904419, 12081476688400, 12081476748178, 12081519794899]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings18Inputs
