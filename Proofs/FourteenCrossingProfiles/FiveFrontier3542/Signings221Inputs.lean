import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings221Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 1, 0, 3, 2, 3, 2, 1, 1, 2, 1]

theorem order_eq : kept[221]! = order := by decide +kernel

def codes : List Nat :=
  [9145007116354, 9145045852498, 9179874894754, 9461917069066, 9461917069795, 9462304489474,
   9462343285477, 11686524319387, 11686911739066, 11686911739795, 11721392104348, 11721779524756,
   11968915060594, 11968953855139, 11968953855868, 11969302480354, 11969341216498, 11969341276276,
   12003782838346, 12003821693317, 12004170258754, 12004209054028]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 1, 1, 1, 9⟩,
  ⟨6, 0, 0, 0, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings221Inputs
