import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings34Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 1, 0, 3, 2, 1, 2, 2, 3, 2]

theorem order_eq : kept[34]! = order := by decide +kernel

def codes : List Nat :=
  [14862479625460, 14862479626180, 14862479626189, 14896997781373, 14896997782102, 14896998312805,
   14896998313534, 14897002498732, 14897003030164, 15144904378972, 15144904379692, 15144904379701,
   15179427252244, 15179427783676, 17404340670811, 17404345453780, 17404345453789, 17404345454518,
   17686770207292, 17686770207301, 17686770208030, 17686774990261, 17686774990990, 17721297863542,
   17721298394974]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings34Inputs
