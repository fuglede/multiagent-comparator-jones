import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings60Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 1, 2, 1, 0, 3, 2, 1, 2, 1, 3, 2]

theorem order_eq : kept[60]! = order := by decide +kernel

def codes : List Nat :=
  [14831098518538, 14834240929828, 15113523272050, 15116665683340, 17341582814866, 17341583346307,
   17344725697891, 17372964340306, 17376102027676, 17376106751596, 17376106816549, 17624007568378,
   17624008099819, 17627150451403, 17627155227811, 17627155293421, 17655389093818, 17655393942397,
   17658531505108, 17658531570061, 17658536287420]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨1, 0, 0, 0, 11⟩,
  ⟨8, 0, 0, 0, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings60Inputs
