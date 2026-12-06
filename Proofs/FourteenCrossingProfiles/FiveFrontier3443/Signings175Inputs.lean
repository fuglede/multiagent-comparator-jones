import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings175Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 3, 2, 2, 1, 3, 3, 2]

theorem order_eq : kept[175]! = order := by decide +kernel

def codes : List Nat :=
  [14919082354639, 14919087136879, 14922569132479, 15232462483519, 15232892944168, 15232892950648,
   15235949261359, 15235949267920, 17460952965208, 17464434370318, 17464439152558, 17774758181926,
   17777814499198, 17778244966327]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings175Inputs
