import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings517Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 1, 1, 2, 1, 3, 2]

theorem order_eq : kept[517]! = order := by decide +kernel

def codes : List Nat :=
  [14799657110266, 14799657169234, 14799657169315, 14803143894667, 14831038163314, 14831038222363,
   14834090294506, 14834090294587, 14834524947715, 14834524954276, 15082086646666, 15082086646747,
   15082086704986, 15082086705796, 15113467699795, 15113467758844, 15116519771938, 15116519772019,
   17341522991002, 17341522991083, 17341523463475, 17341523469307, 17345010247876, 17372904523084,
   17375956116274, 17375956116355, 17376390775963, 17376390781795, 17623952468434, 17623952468515,
   17623952533396, 17658385121395, 17658385127956, 17658385593706, 17658385593787, 17658385652107,
   17658385659397]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 2048 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3542.Signings517Inputs
