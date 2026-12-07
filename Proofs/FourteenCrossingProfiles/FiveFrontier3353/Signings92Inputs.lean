import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings92Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 1, 3, 2, 2, 1, 3, 3, 2]

theorem order_eq : kept[92]! = order := by decide +kernel

def codes : List Nat :=
  [14919082472737, 14919087254977, 14922569191528, 15232462601617, 15232892537386, 15232893068746,
   15235949320408, 15236379256096, 17464434488416, 17464439270656, 17774328429946, 17777814617296,
   17778245084425]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings92Inputs
