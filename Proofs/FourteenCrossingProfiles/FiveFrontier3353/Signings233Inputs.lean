import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings233Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 3, 2, 2, 3, 3, 2]

theorem order_eq : kept[233]! = order := by decide +kernel

def codes : List Nat :=
  [14925749813425, 14929576182064, 14929623427825, 14929624011754, 14929624018234, 15239512573264,
   15239517355504, 15239560402954, 17467610858785, 17467615635112, 17471446202872, 17471484473185,
   17471485057114, 17471485063594, 17471489249512, 17781378400864, 17781382594072, 17781421448314]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings233Inputs
