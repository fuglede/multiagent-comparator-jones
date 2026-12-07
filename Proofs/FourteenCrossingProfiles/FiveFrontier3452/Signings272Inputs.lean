import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings272Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 2, 1, 3, 2, 1, 2, 1, 3, 2]

theorem order_eq : kept[272]! = order := by decide +kernel

def codes : List Nat :=
  [14799718166932, 14799718698292, 14802856325227, 14802856326037, 14802861108196, 14802861109006,
   14831099226460, 14831099692372, 14834237320036, 14834241636364, 14834241637174, 14834242168534,
   15082142920444, 15082143451804, 15085285861708, 15085285862518, 15085290644677, 15085290645487,
   15113523979972, 15113524445884, 15116666389876, 15116666390686, 15116666922046, 17341584526702,
   17372965054870, 17372965519972, 17624009280214, 17655389808382, 17655390273484]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨8, 0, 0, 0, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings272Inputs
