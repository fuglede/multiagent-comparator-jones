import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings70Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 2, 1, 1]

theorem order_eq : kept[70]! = order := by decide +kernel

def codes : List Nat :=
  [8656824420046, 8656824420127, 8687775071575, 8688200224375, 8688205538704, 8691687002134,
   8691687002215, 8691687008047, 11480689311166, 11480689317646, 11480689317727, 11480689369405,
   11480689375966, 11481114463966, 11481114470527, 11481114522205, 11481114528766, 11481119778295,
   11481119784127, 11484176161177, 11484601247638, 11484601313977, 11512070369965, 11512495522765,
   11515551899734, 11515551899815, 11515557155176, 11515557161737, 11515557213415, 11515557219976,
   11515982307976, 11515982314537, 11515982366215, 11515982372776]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings70Inputs
