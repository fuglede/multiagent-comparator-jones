import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings203Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 1, 2, 3, 2]

theorem order_eq : kept[203]! = order := by decide +kernel

def codes : List Nat :=
  [14855121835966, 14855164876126, 14855164882606, 14858996034295, 14859033766606, 14859033773086,
   14886502836526, 14886502895575, 14886545942215, 14886545942296, 14890371727006, 14890371786055,
   14890377041335, 14890377093904, 14890377100384, 14890414832776, 14890420088056, 15137594419168,
   15141420256366, 15141463308838, 15141463309648, 15168970164286, 15168970164367, 15172801262758,
   15172801321807, 15172844368528, 17396987657734, 17397030645406, 17397030704455, 17397030710206,
   17400856548214, 17400861803494, 17400861803575, 17400899535886, 17400899594935, 17400899600686,
   17400904850215, 17400904909264, 17428368664126, 17432237554606, 17432242862374, 17432242863184,
   17432280654544, 17432285909824, 17679460247497, 17683286025565, 17683286025646, 17683286083966,
   17683329071638, 17683329130687, 17683329137977, 17714667150136, 17714710190296]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 2048 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings203Inputs
