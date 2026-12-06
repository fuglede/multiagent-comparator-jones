import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings100Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[100]! = order := by decide +kernel

def codes : List Nat :=
  [9279796618198, 9279796624759, 9311177684287, 9311177685097, 9559083685645, 9559083685726,
   9559083744046, 9562226095630, 11818519977574, 11818519984135, 11821662453817, 11849895729334,
   11849901037102, 11853038198935, 11853038199016, 11853043506865, 11853043512616, 12100944206206,
   12100949513245, 12100949514055, 12104091983737, 12132325259254, 12132325318222, 12132330573583,
   12132330580144, 12135467669806, 12135467728936, 12135467735497]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨8, 0, 0, 0, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings100Inputs
