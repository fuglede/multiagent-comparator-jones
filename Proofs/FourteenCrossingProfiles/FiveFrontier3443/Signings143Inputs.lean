import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings143Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 2, 1, 1, 2, 1, 3, 3, 2]

theorem order_eq : kept[143]! = order := by decide +kernel

def codes : List Nat :=
  [14918595259357, 14918595259438, 14918982620878, 14918982679198, 14922081984790, 14922082037278,
   14922082043110, 14922469398718, 14922469405279, 14922469463599, 14922469936720, 14922469995040,
   15232405796398, 15232405796479, 15232406327110, 15232406327920, 15232745387278, 15232793216887,
   15232793748328, 15235844751190, 15235892574319, 15235893105760, 15236232165118, 15236232171679,
   15236280001288, 17460461553598, 17460461559430, 17460461611918, 17463948337999, 17463948396319,
   17463948402880, 17464287987766, 17464287987847, 17464335226966, 17464335232798, 17464335285286,
   17464335286096, 17464335292657, 17464335758488, 17464335816808, 17774224319998, 17774224325830,
   17774272149607, 17774659570096, 17777710572958, 17777711104399, 17777758934008, 17778097993366,
   17778097999198, 17778098052496, 17778098059057, 17778098524807, 17778098524888]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 2048 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings143Inputs
