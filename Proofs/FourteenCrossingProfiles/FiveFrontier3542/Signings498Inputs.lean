import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings498Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 2, 1, 1, 2]

theorem order_eq : kept[498]! = order := by decide +kernel

def codes : List Nat :=
  [13671111677482, 13671494845714, 13674598402834, 13674598461883, 13674981630115, 13984879220290,
   13984879226041, 13985262395812, 13988366004691, 13988366011252, 13988408991553, 13988749114603,
   13988792161324, 13988792167804, 13988792220373, 13988792226124, 16526744989570, 16526745047890,
   16526745054370, 16527128157802, 16527128224141, 16530231773971, 16530274819882, 16530614942203,
   16530615001252, 16530657989653]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨6, 0, 0, 1, 8⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings498Inputs
