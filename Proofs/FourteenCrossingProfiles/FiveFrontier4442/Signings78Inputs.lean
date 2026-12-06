import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings78Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 0, 3, 2, 1, 1, 2]

theorem order_eq : kept[78]! = order := by decide +kernel

def codes : List Nat :=
  [13671359565184, 13671402611824, 13674459401488, 13674502448209, 13674889395496, 13674889396225,
   13984826252527, 13985213207185, 13988265208048, 13988656939114, 13988699985835, 16213225393513,
   16213263656536, 16213263657265, 16216325223256, 16216368276538, 16216712177914, 16527074253274,
   16527079035514]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 493 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings78Inputs
