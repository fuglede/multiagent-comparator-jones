import Proofs.FourteenCrossingProfiles.FiveFrontier2552.Inputs
import Proofs.FourteenCrossingFiveSigningBatches

namespace Jones.FourteenCrossing.FiveFrontier2552.Signings39Inputs

open AdjacentProjection ThirteenCrossing

def order : List Nat := [0, 1, 2, 1, 0, 1, 2, 3, 2, 1, 2, 1, 3, 2]

theorem order_eq : kept[39]! = order := by decide +kernel

def codes : List Nat :=
  [14799719558701, 14799719558782, 14802857186365, 14802857186446, 14831095835341, 14831095835422,
   14831095888549, 14831100086869, 14831100086950, 14831100618382, 14831100671518, 14834237714533,
   14834237714605, 14834237714614, 14834243028934, 14834243028943, 14834243029024, 15082144312213,
   15082144312294, 15082149095254, 15113524840381, 15113524840462, 15113525371894, 15113525425030,
   15113530207999, 15116667782446, 15116667782455, 15116667782536, 17341584855589, 17341584855670,
   17341585387021, 17344723014685, 17372961663661, 17372965915189, 17372965968415, 17372966499847,
   17376103542853, 17376103542862, 17376103542943, 17376104074375, 17376108325831, 17376108325912,
   17376108857263, 17624009609101, 17624009609182, 17624010140533, 17655390668701, 17655390721927,
   17655391253359, 17658533079343, 17658533079424, 17658533610775, 17658537862312, 17658537862393]

def listed (w : BraidWord 4) : Bool := codes.contains (replayWordCode w)

theorem codes_checked : replayCodes.lookup order = some codes := by decide +kernel

def cachedHints : List LoweringHint := [
  ⟨3, 0, 0, 0, 0⟩,
  ⟨8, 0, 0, 0, 6⟩
]

theorem hints_checked : hints order = cachedHints := by rfl

def words : List (BraidWord 4) := signingsWithSlots 4 order cachedHints

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem words_bounded : words.length ≤ 1024 := by decide +kernel

end Jones.FourteenCrossing.FiveFrontier2552.Signings39Inputs
