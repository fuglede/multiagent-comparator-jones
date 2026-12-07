import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings435Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 3, 2, 1, 3, 2, 1]

theorem order_eq : kept[435]! = order := by decide +kernel

def codes : List Nat :=
  [9270529888771, 9301566573883, 9305053358284, 9556445612602, 9587482297714, 11812390934131,
   11812395716290, 11815877128042, 11843427619243, 11843432402941, 11846918590291, 11846918596852,
   12094820464051, 12094820470612, 12098306657962, 12098311440121, 12125861932861, 12129343343074,
   12129348126772]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨8, 0, 0, 1, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings435Inputs
