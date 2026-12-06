import Proofs.BraidArtinTransport
import Proofs.BraidWindowReplay
import Proofs.EKTClaspBraid

/-! Replay the first 268 grid moves in the Artin and Markov presentation.
Only braid-word changes are stored. The final row exchange is checked
by passing a conjugating crossing along the cuts of the grid. -/

namespace Jones.EKT

open SignedArtin

private def crossing (i : Int) : Crossing 21 :=
  ⟨Fin.ofNat 21 (i.natAbs - 1), if i < 0 then .negative else .positive⟩

private def edits : List (BraidWindowReplay.Edit 21) :=
  [.replace 169 18 (([-21, 20, -19, 18, -17, 16, -15, -14, -13, 12, 11, -10, -9, -8, 7, 9, 10, 12] : List Int).map crossing) 2048,
   .replace 197 5 (([15, 14, 13, 10, 9] : List Int).map crossing) 2048,
   .replace 104 21 (([-19, 17, -16, 15, -14, 13, 12, -11, -10, -9, -8, 7, 6, -7, 8, -10, 9, 11, 10, -12, 11] : List Int).map crossing) 2048,
   .replace 132 2 (([-20, 11] : List Int).map crossing) 2048,
   .replace 131 2 (([-20, -12] : List Int).map crossing) 2048,
   .replace 130 2 (([-20, -13] : List Int).map crossing) 2048,
   .replace 129 2 (([-20, 14] : List Int).map crossing) 2048,
   .replace 128 2 (([-20, -15] : List Int).map crossing) 2048,
   .replace 127 2 (([-20, 16] : List Int).map crossing) 2048,
   .replace 126 2 (([-20, -17] : List Int).map crossing) 2048,
   .replace 125 2 (([-20, 18] : List Int).map crossing) 2048,
   .replace 168 2 (([-21, 12] : List Int).map crossing) 2048,
   .replace 167 2 (([-21, 10] : List Int).map crossing) 2048,
   .insertDistant 165 62 (crossing 5)]

private def intervalWords0 : List (List Int × List Int × List Int) :=
  [([-1], [-1], [-19]),
   ([2], [2], [-19]),
   ([3], [3], [-19]),
   ([4], [4], [-19]),
   ([5], [5], [-19]),
   ([6], [6], [-19]),
   ([7], [7], [-19]),
   ([8], [8], [-19]),
   ([9], [9], [-19]),
   ([10], [10], [-19]),
   ([-11], [-11], [-19]),
   ([12], [12], [-19]),
   ([13], [13], [-19]),
   ([14], [14], [-19]),
   ([-13], [-13], [-19]),
   ([-12], [-12], [-19]),
   ([-11], [-11], [-19]),
   ([-10], [-10], [-19]),
   ([-9], [-9], [-19]),
   ([-8], [-8], [-19]),
   ([-7], [-7], [-19]),
   ([-6], [-6], [-19]),
   ([-5], [-5], [-19]),
   ([-4], [-4], [-19]),
   ([-3], [-3], [-19]),
   ([-2], [-2], [-19]),
   ([1], [1], [-19]),
   ([7], [7], [-19]),
   ([-6], [-6], [-19]),
   ([-5], [-5], [-19])]

private def intervalWords30 : List (List Int × List Int × List Int) :=
  [([-4], [-4], [-19]),
   ([-3], [-3], [-19]),
   ([8], [8], [-19]),
   ([-7], [-7], [-19]),
   ([-6], [-6], [-19]),
   ([-5], [-5], [-19]),
   ([-11], [-11], [-19]),
   ([12], [12], [-19]),
   ([13], [13], [-19]),
   ([-14], [-14], [-19]),
   ([15], [15], [-19]),
   ([14], [14], [-19]),
   ([-13], [-13], [-19]),
   ([-12], [-12], [-19]),
   ([-11], [-11], [-19]),
   ([-10], [-10], [-19]),
   ([9, 8], [9, 8], [-19]),
   ([-7], [-7], [-19]),
   ([-6], [-6], [-19]),
   ([-11], [-11], [-19]),
   ([10], [10], [-19]),
   ([9], [9], [-19]),
   ([-8], [-8], [-19]),
   ([-7], [-7], [-19]),
   ([10], [10], [-19]),
   ([-9], [-9], [-19]),
   ([-8], [-8], [-19]),
   ([12], [12], [-19]),
   ([13], [13], [-19]),
   ([-14], [-14], [-19])]

private def intervalWords60 : List (List Int × List Int × List Int) :=
  [([-15], [-15], [-19]),
   ([16, 15], [16, 15], [-19]),
   ([14], [14], [-19]),
   ([-13], [-13], [-19]),
   ([-12], [-12], [-19]),
   ([11], [11], [-19]),
   ([-10], [-10], [-19]),
   ([-9], [-9], [-19]),
   ([10], [10], [-19]),
   ([11], [11], [-19]),
   ([12], [12], [-19]),
   ([13], [13], [-19]),
   ([-12], [-12], [-19]),
   ([11], [11], [-19]),
   ([-10], [-10], [-19]),
   ([9, 8, 7, 6, 5, 4], [9, 8, 7, 6, 5, 4], [-19]),
   ([11], [11], [-19]),
   ([12, 11], [12, 11], [-19]),
   ([10, 9, 8, 7], [10, 9, 8, 7], [-19]),
   ([6, 5], [6, 5], [-19]),
   ([-10, -11], [-10, -11], [-19]),
   ([-14], [-14], [-19]),
   ([-17], [-17], [-19]),
   ([16], [16], [-19]),
   ([-15], [-15], [-19]),
   ([14], [14], [-19]),
   ([-13], [-13], [-19]),
   ([12], [12], [-19]),
   ([-11], [-11], [-19]),
   ([10], [10], [-19])]

private def intervalWords90 : List (List Int × List Int × List Int) :=
  [([-18, -19], [-18, -19], [-18]),
   ([17], [18, 17], []),
   ([-16], [-16], []),
   ([15], [15], []),
   ([-14], [-14], []),
   ([13, 12], [13, 12], []),
   ([-11], [-11], []),
   ([-10], [-10], []),
   ([-9], [-9], []),
   ([-8], [-8], []),
   ([7, 6], [7, 6], []),
   ([-7], [-7], []),
   ([8], [8], []),
   ([-10], [-10], []),
   ([9], [9], []),
   ([11, 10], [11, 10], []),
   ([-12], [-12], []),
   ([11], [11], []),
   ([-20], [-20], []),
   ([18], [18], []),
   ([-17], [-17], []),
   ([16], [16], []),
   ([-15], [-15], []),
   ([14], [14], []),
   ([-13], [-13], []),
   ([-12], [-12], []),
   ([11], [11], []),
   ([19], [19], []),
   ([-18], [-18], []),
   ([17], [17], [])]

private def intervalWords120 : List (List Int × List Int × List Int) :=
  [([-16], [-16], []),
   ([15], [15], []),
   ([-14], [-14], []),
   ([13], [13], []),
   ([-12], [-12], []),
   ([11], [11], []),
   ([-10], [-10], []),
   ([-9], [-9], []),
   ([-8], [-8], []),
   ([7], [7], []),
   ([-6], [-6], []),
   ([-5], [-5], []),
   ([-4], [-4], []),
   ([3, 2], [3, 2], []),
   ([4, 3], [4, 3], []),
   ([5, 4], [5, 4], []),
   ([6, 5], [6, 5], []),
   ([10], [10], []),
   ([11], [11], []),
   ([-10], [-10], []),
   ([-9], [-9], []),
   ([-8], [-8], []),
   ([-7], [-7], []),
   ([6, 5], [6, 5], []),
   ([8], [8], []),
   ([9], [9], []),
   ([-21], [-21], []),
   ([10], [10], []),
   ([12], [12], []),
   ([20], [20], [])]

private def intervalWords150 : List (List Int × List Int × List Int) :=
  [([-19], [-19], []),
   ([18], [18], []),
   ([-17], [-17], []),
   ([16], [16], []),
   ([-15], [-15], []),
   ([-14], [-14], []),
   ([-13], [-13], []),
   ([12, 11], [12, 11], []),
   ([-10], [-10], []),
   ([-9], [-9], []),
   ([-8], [-8], []),
   ([7], [7], []),
   ([9], [9], []),
   ([10], [10], []),
   ([12, 11], [12, 11], []),
   ([-12], [-12], []),
   ([13], [13], []),
   ([14], [14], []),
   ([-13], [-13], []),
   ([12, 11], [12, 11], []),
   ([-10], [-10], []),
   ([-9], [-9], []),
   ([8], [8], []),
   ([15, 14, 13], [15, 14, 13], []),
   ([10, 9], [10, 9], []),
   ([-16], [-16], []),
   ([-15], [-15], []),
   ([-14], [-14], []),
   ([-13], [-13], []),
   ([-12], [-12], [])]

private def intervalWords180 : List (List Int × List Int × List Int) :=
  [([-11], [-11], []),
   ([10], [10], []),
   ([-11], [-11], []),
   ([17, 16, 15, 14, 13], [17, 16, 15, 14, 13], []),
   ([-18], [-18], []),
   ([-17], [-17], []),
   ([-16], [-16], []),
   ([-15], [-15], []),
   ([-14], [-14], []),
   ([-13], [-13], []),
   ([-12], [-12], []),
   ([-11], [-11], []),
   ([-10], [-10], []),
   ([-9], [-9], []),
   ([-8], [-8], []),
   ([-7], [-7], []),
   ([-5, -6], [-5, -6], []),
   ([-5], [-5], []),
   ([-4], [-4], []),
   ([-3], [-3], []),
   ([-2], [-2], []),
   ([19, 18, 17, 16, 15], [19, 18, 17, 16, 15], []),
   ([-20], [-20], []),
   ([-19], [-19], []),
   ([-18], [-18], []),
   ([-17], [-17], []),
   ([-16], [-16], []),
   ([-15], [-15], []),
   ([21, 20, 19, 18, 17], [21, 20, 19, 18, 17], []),
   ([], [-19], [-19])]

private def intervalWords210 : List (List Int × List Int × List Int) :=
  [([-16], [-16], [-19])]

private def rawTransport : List Int × List (List Int × List Int × List Int) :=
  ([-19], intervalWords0 ++ intervalWords30 ++ intervalWords60 ++ intervalWords90 ++ intervalWords120 ++ intervalWords150 ++ intervalWords180 ++ intervalWords210)

private def frame : BraidWord 21 := rawTransport.1.map crossing

private def intervals : List (Interval 21) :=
  rawTransport.2.map fun (source,target,nextFrame) =>
    ⟨source.map crossing,target.map crossing,nextFrame.map crossing⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checkedEdits :
    BraidWindowReplay.check unitCandidateBraid.word (sourceWord intervals) edits = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem checkedTransport : transportCheck 128 frame frame intervals = true := by
  decide +kernel

/-- The braid word read after the first row exchange checked by transport. -/
def unitCandidateAfterGridRow : Braid := ⟨21,targetWord intervals⟩

set_option maxRecDepth 8192 in
/-- The initial rectangular simplification has a fixed-width Markov replay. -/
theorem unitCandidateBraid_markov_grid_prefix :
    MarkovEquivalent unitCandidateBraid unitCandidateAfterGridRow :=
  (BraidWindowReplay.check_sound checkedEdits).trans
    (transportCheck_markov checkedTransport)

end Jones.EKT
