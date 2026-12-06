import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings326Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 1, 2, 3, 2]

theorem order_eq : kept[326]! = order := by decide +kernel

def codes : List Nat :=
  [14858975491804, 14859014345965, 14859014346046, 14886482405491, 14886482405572, 14890356551413,
   15141443823397, 15141443823478, 15168911882923, 15168911883004, 15168911941324, 17397005969485,
   17400880108765, 17400880167733, 17400880167814, 17428348227259, 17428348227340, 17679435446917,
   17683309645165, 17683309645246, 17683309703485, 17683309704295, 17710777704691, 17710777704772]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨6, 0, 0, 0, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings326Inputs
