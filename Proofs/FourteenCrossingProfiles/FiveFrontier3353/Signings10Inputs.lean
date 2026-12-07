import Proofs.FourteenCrossingProfiles.FiveFrontier3353.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3353.Signings10Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 2, 3, 2, 1, 2, 1, 3]

theorem order_eq : kept[10]! = order := by decide +kernel

def codes : List Nat :=
  [18813472672816, 18813472672897, 18813515712976, 18813515713057, 18813515718889, 19095902202736,
   19095902202817, 19095902208568, 19095902209378, 19095945248728, 19095945249538, 19095945256099,
   19124183839384, 19124183904994, 19124221578256, 19124221637305, 19124226886105, 19124226886186,
   19124226945154, 21355333186735, 21355333186816, 21383657870104, 21383657870185, 21637762722487,
   21637762723297, 21666044353384, 21666044359864, 21666044359945, 21666044418913, 21666049667713,
   21666049726762, 21666087400024, 21666087400105, 21666087405856, 21666087406666, 21666087465634]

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

end Jones.FourteenCrossing.FiveFrontier3353.Signings10Inputs
