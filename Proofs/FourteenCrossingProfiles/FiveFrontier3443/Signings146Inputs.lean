import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings146Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 1, 2, 1, 3, 2, 3]

theorem order_eq : kept[146]! = order := by decide +kernel

def codes : List Nat :=
  [19719897910246, 19719897911056, 19720285330735, 19720285331545, 19723336865038, 19723723748254,
   19723723754815, 19723724220646, 19723724285527, 19723771584424, 22010714665462, 22010714730343,
   22011102085951, 22011102091702, 22011102150751, 22011102151561, 22014154151614, 22014201449863,
   22014588870352, 22014588876913]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨11, 0, 0, 0, 3⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings146Inputs
