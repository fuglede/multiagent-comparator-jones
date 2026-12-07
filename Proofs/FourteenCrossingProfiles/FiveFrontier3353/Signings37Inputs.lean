import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings37Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 1, 3, 3, 2, 2, 3, 2, 1]

theorem order_eq : kept[37]! = order := by decide +kernel

def codes : List Nat :=
  [9590931534241, 9594805673521, 9594805739050, 11819034064000, 11850415124338, 11850415655779,
   11854241499538, 11854242030979, 12101463535600, 12101464067041, 12105289910800, 12105290442241,
   12132796831048, 12132797361760, 12136670970328, 12136671501040]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings37Inputs
