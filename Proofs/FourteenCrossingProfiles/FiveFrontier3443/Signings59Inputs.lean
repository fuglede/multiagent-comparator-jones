import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings59Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 3, 2, 2, 1, 3, 2, 1, 1]

theorem order_eq : kept[59]! = order := by decide +kernel

def codes : List Nat :=
  [8659526502286, 8659526502367, 8687033940934, 8687033941015, 8687373538375, 8687420777575,
   8687421367984, 8690907561247, 11479900416526, 11479900422277, 11479947655726, 11479947661477,
   11479948246135, 11480287836205, 11480335075405, 11483387207488, 11483434439398, 11483434446688,
   11483774037406, 11483774037487, 11483774627167, 11483821866367, 11511281476054, 11511281476135,
   11511328715335, 11511329305015, 11511668895814, 11511716135014, 11514768267097, 11514815506297,
   11515155681025, 11515155686776, 11515202920225, 11515202925976]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings59Inputs
