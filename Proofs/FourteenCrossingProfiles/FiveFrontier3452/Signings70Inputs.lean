import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings70Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 2, 2, 1, 0, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[70]! = order := by decide +kernel

def codes : List Nat :=
  [9276650438635, 9308026715275, 9559075192147, 9559080506557, 9590456783197, 9590461558876,
   11821658677516, 11821658736565, 11853034954156, 11853035013205, 11853040327615, 12100946334886,
   12104088804487, 12132322611526, 12135465081127]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨8, 0, 0, 0, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings70Inputs
