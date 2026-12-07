import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings412Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 1, 1, 2, 1]

theorem order_eq : kept[412]! = order := by decide +kernel

def codes : List Nat :=
  [9144997324345, 9144997324426, 9179907736123, 9179907736204, 9462337272604, 11686863151945,
   11686863152755, 11686900944115, 11721338786746, 11721343576276, 11721381360994, 11721381367636,
   11721773563723, 11721773564533, 11968900485697, 11968900485778, 11969292682675, 11969330474035,
   11969335263565, 12003773106196, 12003810897475, 12003810897556, 12004198317964]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨5, 0, 0, 1, 9⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings412Inputs
