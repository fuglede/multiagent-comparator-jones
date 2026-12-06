import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings102Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 2, 3, 3, 2, 1]

theorem order_eq : kept[102]! = order := by decide +kernel

def codes : List Nat :=
  [9319174270534, 9319174277095, 9319174808455, 9319174809265, 9601254591877, 9601254591958,
   9601254650278, 9601603747966, 11825823577798, 11826172793503, 11826172793584, 11860690883806,
   11860690890367, 11860691415166, 11861040106153, 11861040631033, 11861040636784, 12108252582838,
   12108253107718, 12108253166686, 12108602264374, 12108602323504, 12108602330065, 12143120419477,
   12143120420287, 12143120951647, 12143120958208, 12143469636073]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨7, 0, 0, 0, 7⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings102Inputs
