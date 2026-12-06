import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings71Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 3, 2, 1, 1]

theorem order_eq : kept[71]! = order := by decide +kernel

def codes : List Nat :=
  [8661075948046, 8661075948127, 8688582861895, 8688583386694, 8688583386775, 8688583392607,
   8692409237095, 8692457066704, 11481497101486, 11481497108047, 11481497159725, 11481497166286,
   11481497632198, 11481497698537, 11485323476686, 11485323483166, 11485323483247, 11485323534925,
   11485323541486, 11485324073737, 11485371306295, 11485371312127, 11512830921814, 11512830921895,
   11512878160285, 11512878692536, 11512878699097, 11512878750775, 11512878757336, 11516704535485,
   11516705067736, 11516705074297, 11516705125975, 11516705132536]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings71Inputs
