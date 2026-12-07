import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings208Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 1, 2, 3, 2, 3]

theorem order_eq : kept[208]! = order := by decide +kernel

def codes : List Nat :=
  [19726493854942, 19726493913991, 19726494444622, 19726494451183, 19726494451993, 19729976387086,
   19729976393647, 19729981176535, 19729981177345, 22016880798238, 22016881335430, 22016881336240,
   22020363277894, 22020367582558, 22020368119831, 22020368120641]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨11, 0, 0, 0, 3⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings208Inputs
