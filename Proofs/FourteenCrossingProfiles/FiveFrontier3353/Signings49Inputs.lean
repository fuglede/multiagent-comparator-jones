import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings49Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 2, 2, 1]

theorem order_eq : kept[49]! = order := by decide +kernel

def codes : List Nat :=
  [9535063615408, 9535063673728, 9535063680208, 9535488768208, 9535488826528, 9535488833008,
   9535494082537, 9538550465419, 9538975551880, 9538975618219, 11763118854208, 11763118913257,
   11763544007008, 11763544066057, 11763549380386, 11767030849729, 12076929442927, 12077354595727,
   12080416228138, 12080416234618, 12080416287187, 12080416292938, 12080841380938, 12080841387418,
   12080841439987, 12080841445738]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings49Inputs
