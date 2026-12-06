import Proofs.FourteenCrossingProfiles.FiveFrontier4442.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier4442.Signings145Inputs

open ThirteenCrossing

def order : List Nat := [0, 0, 0, 1, 2, 1, 0, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[145]! = order := by decide +kernel

def codes : List Nat :=
  [9559080504856, 9562218132520, 9562222973809, 9590456781496, 9590461557904, 9593599250449,
   11821658734945, 11853035011585, 11853040325266, 11853040325995, 12104084019169, 12104088264865,
   12104088802138, 12135464541505, 12135465078778, 12135469323745, 12135469861747]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def words : List (BraidWord 4) := unlistedFiveSignings hints listed order

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 495 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier4442.Signings145Inputs
