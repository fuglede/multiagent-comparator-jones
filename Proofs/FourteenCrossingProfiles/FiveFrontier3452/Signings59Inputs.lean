import Proofs.FourteenCrossingProfiles.FiveFrontier3452.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3452.Signings59Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 0, 2, 1, 0, 2, 1, 3, 2, 1, 2, 3, 2]

theorem order_eq : kept[59]! = order := by decide +kernel

def codes : List Nat :=
  [14859487429732, 14859487488772, 14859491746051, 14887730395027, 15141873919492, 15141873978532,
   15141878235811, 17401309685731, 17401309744771, 17401314527659, 17401352732452, 17401352791411,
   17401352791492, 17429591440387, 17429596748965, 17429634487198, 17429639211118, 17429639270077,
   17429639270158, 17683739222212, 17683739281171, 17683739281252, 17683782268933, 17683782327973,
   17712020976958, 17712025700878, 17712025759837, 17712025759918]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨3, 0, 0, 1, 11⟩,
  ⟨9, 0, 0, 0, 5⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3452.Signings59Inputs
