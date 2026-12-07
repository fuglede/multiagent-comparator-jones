import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings22Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 1, 0, 2, 1, 3, 2, 2, 3, 3, 2, 1]

theorem order_eq : kept[22]! = order := by decide +kernel

def codes : List Nat :=
  [9319306168504, 9566442708175, 9566873116336, 9566873174575, 11825879000023, 11826308935792,
   11826309466423, 11860741523062, 11860746312592, 12108307946014, 12108308470894, 12108733688494,
   12108738412414, 12143171065294]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings22Inputs
