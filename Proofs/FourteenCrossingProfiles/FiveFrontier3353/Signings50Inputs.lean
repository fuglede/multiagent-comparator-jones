import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings50Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 3, 2, 2, 1]

theorem order_eq : kept[50]! = order := by decide +kernel

def codes : List Nat :=
  [9535871405728, 9535871464048, 9535871470528, 9535871936440, 9535872002779, 9539697780928,
   9539697839248, 9539697845728, 9539698377979, 9539745610537, 11763926644528, 11763926703577,
   11763927234289, 11767753019728, 11767753078777, 11767800908386, 12077737233247, 12077737765498,
   12077737771978, 12077737824547, 12077737830298, 12081563608447, 12081564140698, 12081564147178,
   12081564199747, 12081564205498]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings50Inputs
