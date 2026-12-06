import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings527Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 3, 2, 1, 2, 1, 3, 2]

theorem order_eq : kept[527]! = order := by decide +kernel

def codes : List Nat :=
  [14799718573714, 14802856207939, 14802860984266, 14802860990827, 14802860990908, 14831099049313,
   14831099049394, 14834237260987, 14834242043956, 15082143327226, 15085285737778, 15085285744339,
   15085285744420, 15085290526579, 15085290527389, 15113523802825, 15113523802906, 15116666797468,
   15116671580437, 17344726812595, 17344726812676, 17344726819156, 17372964871081, 17372964871162,
   17376102498826, 17627151566107, 17627151566188, 17627151572668, 17655389624593, 17655389624674,
   17655394406914]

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

end Jones.FourteenCrossing.FiveFrontier3542.Signings527Inputs
