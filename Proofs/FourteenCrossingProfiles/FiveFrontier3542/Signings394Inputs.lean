import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings394Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 3, 2, 1, 1]

theorem order_eq : kept[394]! = order := by decide +kernel

def codes : List Nat :=
  [8660172557395, 8660172557476, 8691553616275, 8691553617085, 11480631921289, 11480631922099,
   11480631973777, 11480980599073, 11480980605634, 11480981137075, 11480981137885, 11484118174249,
   11484118175059, 11484118226737, 11484118765549, 11484467390035, 11484467390845, 11484467863237,
   11484467921476, 11512012443625, 11512012443706, 11512012501945, 11512012974337, 11512012975147,
   11512361599633, 11512362138445, 11512362190123, 11512362190933, 11515499227297, 11515499228107,
   11515499759548, 11515499766109, 11515848391405, 11515848443083, 11515848443893]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨7, 0, 0, 0, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings394Inputs
