import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings230Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 1, 2, 3, 3, 2, 2, 3, 2]

theorem order_eq : kept[230]! = order := by decide +kernel

def codes : List Nat :=
  [14864145166144, 14864149948384, 14898582542944, 15146149024945, 15146579485594, 15181016278465,
   15181016862394, 15181016868874, 17406010993744, 17406015186952, 17440452563752, 17688010070305,
   17688014846632, 17688440530954, 17722877323825, 17722877907754, 17722877914234, 17722882100152]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3353.Signings230Inputs
