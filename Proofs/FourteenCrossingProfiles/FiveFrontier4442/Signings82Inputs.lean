import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings82Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 0, 3, 2, 3, 2, 1, 1, 2]

theorem order_eq : kept[82]! = order := by decide +kernel

def codes : List Nat :=
  [13674686681089, 13675035306304, 13675035831184, 13675035837745, 13985010491968, 13985010492049,
   13985359589656, 13985359649515, 13988496745738, 13988497210759, 13988846433106, 13988846433187,
   16216551977977, 16216552509418, 16216901075665, 16216901128072, 16216901600545, 16216901665345,
   16526875723975, 16526875724056, 16527224946403, 16530362507647, 16530711665113, 16530711665194,
   16530712196554]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 487 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings82Inputs
