import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings173Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 3, 3, 2, 2, 1, 3, 2]

theorem order_eq : kept[173]! = order := by decide +kernel

def codes : List Nat :=
  [14800235140927, 14804061516127, 14804109339256, 14804109345736, 14831616193975, 14831616200536,
   14835442569175, 15086491051879, 17345974577014, 17373481431814, 17377307807014, 17377355636623,
   17628356880208, 17659737342766]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings173Inputs
