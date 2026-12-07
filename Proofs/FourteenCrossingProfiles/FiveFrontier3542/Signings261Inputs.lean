import Proofs.FourteenCrossingProfiles.FiveFrontier3542.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3542.Signings261Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 1, 0, 2, 1, 3, 2, 1, 2, 3, 2, 1]

theorem order_eq : kept[261]! = order := by decide +kernel

def codes : List Nat :=
  [9276651644401, 9279794586475, 9308027921041, 9311170863115, 9311175652645, 9559081121833,
   9562224063907, 9590457398473, 9593600340547, 11818517420242, 11818517479291, 11821660421365,
   11849893696882, 11849893755931, 11853036698005, 12100942167193, 12100946956723, 12100947015772,
   12104089898797, 12132323233363, 12132323292412, 12132328015522, 12135466175437]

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

end Jones.FourteenCrossing.FiveFrontier3542.Signings261Inputs
