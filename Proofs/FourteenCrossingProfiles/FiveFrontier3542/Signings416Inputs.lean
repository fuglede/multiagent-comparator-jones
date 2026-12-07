import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings416Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 1, 1, 2, 1]

theorem order_eq : kept[416]! = order := by decide +kernel

def codes : List Nat :=
  [9145007244658, 9145046039122, 9462304559539, 9462343354003, 9462343413052, 11686485652498,
   11686524446962, 11686873072177, 11686911861619, 11686911868180, 11721353437459, 11721779653141,
   11968915182418, 11969341398100, 12003782967379, 12003782973940, 12003821761843, 12004170387058,
   12004209183061]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨6, 0, 0, 0, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings416Inputs
