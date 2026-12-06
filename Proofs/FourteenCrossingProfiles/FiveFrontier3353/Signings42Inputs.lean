import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings42Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 1, 3]

theorem order_eq : kept[42]! = order := by decide +kernel

def codes : List Nat :=
  [18852544681048, 18852932101456, 18852932101537, 19100106432568, 19100106439129, 19100493853057,
   19100493859537, 19100493859618, 19134974216719, 19134974283058, 19135361637208, 19135361638018,
   19135361644498, 19135361696986, 21394371714103, 21394371714184, 21394371720016, 21394371778984,
   21394371779794, 21394410515128, 21394410515938, 21394759133944, 21394759200283, 21394797929056,
   21394797929866, 21641933472184, 21641933472265, 21642320892025, 21676801249855, 21676801250665,
   21676801257226, 21676801315465, 21676840051609, 21677188671154, 21677188677715, 21677188735954,
   21677227465537]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings42Inputs
