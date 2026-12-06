import Proofs.FourteenCrossingProfiles.FiveFrontier3443.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier3443.Signings142Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 0, 1, 0, 2, 3, 3, 2, 1, 1, 2, 1, 3, 2]

theorem order_eq : kept[142]! = order := by decide +kernel

def codes : List Nat :=
  [14799663546526, 14799663546607, 14799668328766, 14799668329576, 14802719863798, 14803149740518,
   14803150330927, 14803155113896, 14830614139006, 14831044015726, 14831044599655, 14831049382624,
   14834100916846, 14834100923407, 14834530793566, 14834530800127, 14834531390536, 14834535583096,
   15082092492517, 15082092492598, 15085579276270, 15113473545646, 15113473551478, 15116960335879,
   15116965118848, 17341103684134, 17341103689966, 17341533560854, 17341533566686, 17341534151263,
   17345020935664, 17372479960774, 17372484743743, 17372914620463, 17372915210872, 17375966745094,
   17375966750926, 17375971528063, 17375971528144, 17376396621814, 17376396627646, 17376401404864,
   17623963096606, 17655344156215, 17655344162776, 17658396281656, 17658396288217, 17658400474054,
   17658400474135, 17658826157566, 17658826158376, 17658826164937, 17658830940616]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := []

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 2048 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier3443.Signings142Inputs
