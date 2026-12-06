import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings57Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 0, 2, 3, 2, 1, 1, 2, 2, 3]

theorem order_eq : kept[57]! = order := by decide +kernel

def codes : List Nat :=
  [19377866900971, 19377905164723, 19377909888724, 19377909888733, 19377909947773, 19377909947782,
   19687803292171, 19687841555923, 19687846279933, 19687846338973, 21915901512172, 21915901571212,
   21919727946331, 21919770934084, 21919770934093, 21919770993133, 21919770993142, 22229664337531,
   22229707325293, 22229707384333]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨3, 0, 0, 1, 10⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings57Inputs
