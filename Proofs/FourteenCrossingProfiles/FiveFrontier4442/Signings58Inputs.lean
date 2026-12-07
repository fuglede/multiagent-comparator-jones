import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings58Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 2, 1]

theorem order_eq : kept[58]! = order := by decide +kernel

def codes : List Nat :=
  [9220513319056, 9534323318095, 9534710738503, 9534710738584, 9537771904354, 9538159324843,
   11762379147385, 11765827136512, 11765827661392, 11765827667953, 12076189212034, 12076189677055,
   12076577097544, 12079638263314, 12079638263395, 12080025683803]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 496 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings58Inputs
