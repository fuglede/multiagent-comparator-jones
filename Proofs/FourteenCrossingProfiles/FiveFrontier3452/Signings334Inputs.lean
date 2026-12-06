import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings334Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 1, 2, 1, 2, 3, 2]

theorem order_eq : kept[334]! = order := by decide +kernel

def codes : List Nat :=
  [14859272626291, 14859272626372, 14887601561269, 14887601620237, 14887601620318, 15141702103723,
   15141702103804, 15170031097669, 15170031097750, 15170031155989, 15170031156799, 17401138448059,
   17401138448140, 17401185687340, 17401186218781, 17429419618957, 17429467442005, 17429467442086,
   17683567925491, 17683567925572, 17683567983892, 17711849096389, 17711896919437, 17711896919518]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨9, 0, 0, 0, 5⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings334Inputs
