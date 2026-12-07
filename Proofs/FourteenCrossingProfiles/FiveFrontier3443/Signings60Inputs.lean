import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings60Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 1, 3, 3, 2, 1, 1]

theorem order_eq : kept[60]! = order := by decide +kernel

def codes : List Nat :=
  [8657115413518, 8657115413599, 8688496414159, 8688496472479, 8692327565686, 8692327565767,
   8692365304639, 8692370618968, 11481367666078, 11481367671829, 11481367724398, 11481367731688,
   11481405463918, 11481405463999, 11481410711989, 11481410777599, 11485236556558, 11485236562309,
   11485236622168, 11485241870887, 11485279602469, 11485279668079, 11512748725687, 11512748791297,
   11512791771598, 11512791831457, 11512791837208, 11516617616086, 11516617616167, 11516617681777,
   11516622929767, 11516660662078, 11516660721937, 11516660727688]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings60Inputs
