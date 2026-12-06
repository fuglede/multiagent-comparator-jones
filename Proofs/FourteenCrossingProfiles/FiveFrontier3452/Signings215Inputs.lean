import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings215Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 3, 2, 2, 1]

theorem order_eq : kept[215]! = order := by decide +kernel

def codes : List Nat :=
  [9220883969548, 9220883969629, 9224370694900, 9224370694981, 9534655763236, 9534694564990,
   9538142488588, 9538181290342, 11762323582276, 11762362318420, 11762711002684, 11762749738909,
   11762749797148, 11762749797958, 11765810307628, 11765810366596, 11766197728036, 11766236522500,
   11766236523310, 11766236575798, 11766236582359, 12076134112756, 12076134119317, 12076134171724,
   12076134171805, 12076560387487, 12079620897076, 12079620897157, 12079620956206, 12080008376695,
   12080047112839]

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

end Jones.FourteenCrossing.FiveFrontier3452.Signings215Inputs
