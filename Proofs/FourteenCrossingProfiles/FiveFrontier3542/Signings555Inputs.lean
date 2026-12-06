import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings555Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 1, 1, 2, 3, 2]

theorem order_eq : kept[555]! = order := by decide +kernel

def codes : List Nat :=
  [14858938107226, 14858938586098, 14858938586179, 14858938638667, 14858942890195, 14858942896675,
   14886407236114, 14886407236195, 14890319114347, 14890319173396, 14890323897316, 15137455713067,
   15141367591138, 15141367591219, 15141367643707, 15141368175148, 15168836241154, 15168836241235,
   15168836771947, 17400803876506, 17400804407866, 17400804407947, 17400808659475, 17400808718524,
   17400808724275, 17428273057882, 17428273057963, 17432184941947, 17679321541396, 17683233412906,
   17683233412987, 17683233943618, 17683233944428, 17683233950260, 17710702062922, 17710702063003,
   17710702601005]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 2048 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings555Inputs
