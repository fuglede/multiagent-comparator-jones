import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings150Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 2, 1, 3, 2]

theorem order_eq : kept[150]! = order := by decide +kernel

def codes : List Nat :=
  [14799720646990, 14799720699478, 14799720706039, 14802857802262, 14802863116591, 14831101700038,
   14831101759087, 14834238855310, 14834244176200, 15085287338014, 17341586468758, 17372967528367,
   17376104624590, 17376109938919, 17376109997968, 17658534160342]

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

end Jones.FourteenCrossing.FiveFrontier3443.Signings150Inputs
