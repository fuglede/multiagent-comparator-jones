import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings52Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 2, 3, 2, 1]

theorem order_eq : kept[52]! = order := by decide +kernel

def codes : List Nat :=
  [9563460167971, 9590928227497, 9594802425016, 9594802425826, 9594802432306, 11822896400770,
   11822896459819, 11850364460296, 11850364519345, 11854238724154, 12105325930690, 12105325937170,
   12105325989739, 12105325995490, 12132793990216, 12132793996696, 12132794049265, 12132794055016,
   12136668195025, 12136668253345]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings52Inputs
