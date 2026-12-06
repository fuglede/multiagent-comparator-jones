import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings80Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 2, 1, 3, 3, 2, 1]

theorem order_eq : kept[80]! = order := by decide +kernel

def codes : List Nat :=
  [9318087658045, 9318087658126, 9318126452590, 9318475077886, 9318513866518, 9600943402999,
   9600943461967, 9600943462777, 11825085701494, 11825124496606, 11825473121902, 11825511917176,
   11859953479894, 11859953485645, 11859953486455, 11859953538862, 11859953545423, 11860379702137,
   11860379754625, 12107515178926, 12107515231414, 12107941447015, 12107941447096, 12107941453657,
   12142383016375, 12142383081904, 12142809232057, 12142809290296]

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

end Jones.FourteenCrossing.FiveFrontier3443.Signings80Inputs
