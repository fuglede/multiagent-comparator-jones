import Proofs.BandMarkovReplay
import Proofs.FourteenCrossingProfileBatches

/-! Checked band replays for individual five-strand fourteen-crossing signings. -/

namespace Jones.FourteenCrossing.FiveBandCases

open AdjacentProjection SingletonCut ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private structure Case where
  source : BraidWord 4
  conjugator : BraidWord 4
  seed : BandMarkovReplay.Word
  edits : List BandMarkovReplay.Edit

private def Case.check (recipe : Case) : Bool :=
  BandMarkovReplay.checkFrom recipe.source recipe.conjugator recipe.seed shorteningTarget recipe.edits

private def initialCases : List Case := [
  ⟨[p 0, p 0, m 1, m 1, p 0, m 1, m 1, p 2, m 1, p 3, m 2, p 1, p 3, p 3], [p 2, p 1, m 2, p 2, p 3, p 3, p
    3], [⟨0,1,.negative⟩, ⟨0,3,.negative⟩, ⟨0,3,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩, ⟨3,4,.positive⟩,
    ⟨1,2,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,4,.negative⟩], [.turn 2 0, .stabilize 0 .positive,
    .rewrite 4 [⟨3,4,.positive⟩, ⟨0,3,.positive⟩], .rewrite 10 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨0,3,.positive⟩, ⟨2,3,.negative⟩], .rewrite 9 [⟨3,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨0,3,.positive⟩, ⟨2,3,.negative⟩], .rewrite 10 [⟨0,4,.positive⟩, ⟨3,4,.positive⟩], .trim 5, .rewrite 7
    [⟨2,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨1,3,.negative⟩, ⟨0,3,.positive⟩], .rewrite 2
    [⟨0,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨3,4,.positive⟩], .rewrite 6
    [⟨3,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1 [⟨2,4,.positive⟩, ⟨0,1,.positive⟩], .rewrite 1
    [⟨1,3,.negative⟩, ⟨0,3,.positive⟩], .trim 1, .turn 3 0]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, m 2, p 1, p 0, m 3, m 3, p 2, p 1, m 3], [p 2, p 1, m 2, p 0, p 3, p 2, p 1,
    m 2, p 2, p 1, m 2, p 3, p 2, p 1, p 0, m 1, m 2, p 3, p 2, p 1, m 2, m 3, p 1, p 0, m 1, p 3, p 2, p 1, m
    2, m 3], [⟨1,2,.negative⟩, ⟨3,4,.negative⟩, ⟨0,3,.positive⟩, ⟨0,3,.positive⟩, ⟨2,4,.positive⟩,
    ⟨0,1,.positive⟩], [.rewrite 5 [⟨1,2,.negative⟩, ⟨0,2,.positive⟩], .trim 1]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, m 2, p 1, p 0, m 3, p 2, p 1, m 3, m 3], [m 2, m 2, m 3, p 3, p 2, p 1, m 0,
    m 1, m 2, m 3, m 3, p 1, m 0, m 1, m 0, m 3, m 0, m 1], [⟨0,1,.negative⟩, ⟨1,3,.negative⟩,
    ⟨0,2,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.positive⟩, ⟨1,3,.positive⟩], [.trim 4]⟩,
  ⟨[p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 0, m 1, m 3, p 2, m 3, m 3], [p 3, p 2, m 3], [⟨2,3,.negative⟩,
    ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,4,.positive⟩, ⟨3,4,.negative⟩,
    ⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨2,3,.negative⟩], [.rewrite 5 [⟨1,3,.negative⟩, ⟨1,4,.positive⟩],
    .rewrite 5 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1
    [⟨1,2,.negative⟩, ⟨2,3,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 1, m 0, m 2, p 1, m 3, m 3, p 2, m 3], [p 1, p 3, p 2, m 3],
    [⟨2,4,.negative⟩, ⟨0,2,.negative⟩, ⟨0,4,.negative⟩, ⟨0,2,.positive⟩, ⟨0,2,.positive⟩, ⟨2,3,.negative⟩,
    ⟨1,4,.negative⟩, ⟨1,3,.positive⟩, ⟨3,4,.positive⟩, ⟨1,4,.positive⟩], [.rewrite 6 [⟨3,4,.positive⟩,
    ⟨1,4,.negative⟩], .rewrite 6 [⟨2,4,.positive⟩, ⟨0,4,.negative⟩], .rewrite 1 [⟨2,4,.positive⟩,
    ⟨0,4,.negative⟩], .rewrite 8 [⟨0,4,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨0,4,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 2 [⟨2,3,.negative⟩, ⟨0,4,.negative⟩], .rewrite 9 [⟨2,3,.negative⟩,
    ⟨0,3,.negative⟩], .rewrite 9 [⟨2,3,.negative⟩, ⟨0,4,.positive⟩], .rewrite 9 [⟨2,3,.negative⟩,
    ⟨0,4,.positive⟩], .rewrite 9 [⟨2,3,.negative⟩, ⟨3,4,.negative⟩], .trim 2, .rewrite 6 [⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩], .turn 3 0]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, p 1, p 0, p 3, m 2, m 1, m 0, p 3, m 2, m 1], [p 3, p 1, p 3, p 2, p 3],
    [⟨2,4,.negative⟩, ⟨0,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨0,1,.positive⟩, ⟨2,4,.positive⟩,
    ⟨1,2,.positive⟩, ⟨1,3,.positive⟩], [.rewrite 6 [⟨2,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 0
    [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .turn 0 7, .rewrite 2
    [⟨0,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 6, .rewrite 3 [], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, p 1, p 0, m 2, m 1, m 0, p 3, m 2, m 1, p 3], [p 3, p 1, p 3, p 2, p 3, p 3],
    [⟨2,4,.negative⟩, ⟨0,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨0,1,.positive⟩, ⟨2,4,.positive⟩,
    ⟨1,2,.positive⟩, ⟨1,3,.positive⟩], [.rewrite 6 [⟨2,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 0
    [⟨1,3,.positive⟩, ⟨2,3,.positive⟩], .rewrite 1 [⟨3,4,.negative⟩, ⟨2,3,.positive⟩], .turn 0 7, .rewrite 2
    [⟨0,3,.negative⟩, ⟨2,3,.positive⟩], .turn 0 6, .rewrite 3 [], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 0, m 0, p 1, m 3, p 2, m 1, m 3], [p 3, p 2, m 3, p 1, p 2, p 1, m 2,
    p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3, p 0, p 2, p 1, m 2, p 1, p 3, p 2, m 3], [⟨2,4,.positive⟩,
    ⟨0,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,4,.positive⟩, ⟨3,4,.negative⟩, ⟨0,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩, ⟨2,4,.positive⟩, ⟨1,2,.positive⟩], [.stabilize 0 .negative, .rewrite 2 [⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 3 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .trim 5, .rewrite 8 [⟨1,2,.positive⟩, ⟨1,4,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨1,4,.positive⟩], .rewrite 0 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨0,2,.negative⟩,
    ⟨1,2,.positive⟩], .turn 0 9, .rewrite 2 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .turn 0 8, .rewrite 3
    [⟨3,4,.negative⟩, ⟨1,2,.positive⟩], .turn 0 7, .rewrite 4 [⟨3,4,.negative⟩, ⟨1,2,.positive⟩], .turn 0 6,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨1,2,.positive⟩], .turn 0 5, .rewrite 6 [], .rewrite 0 [⟨2,3,.positive⟩,
    ⟨1,3,.negative⟩], .trim 1]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 3, p 2, m 1, m 0, m 0, p 1, p 1, m 3, p 2], [p 3, p 1, p 2, p 1, p 0, m 1, m 2,
    p 2, p 3, p 2, m 3, p 0, p 1, p 3, p 2, m 3, p 2], [⟨0,1,.negative⟩, ⟨3,4,.positive⟩, ⟨1,3,.positive⟩,
    ⟨0,4,.positive⟩, ⟨2,4,.positive⟩, ⟨1,3,.negative⟩], [.trim 2]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, p 2, m 1, m 0, m 0, p 1, p 1, m 3, p 2, m 3], [p 3, p 1, p 2, p 1, p 0, m 1, m 2,
    p 3, p 0, p 2, p 1, m 2, p 3, p 2, m 3, p 3, p 2, m 3], [⟨0,1,.negative⟩, ⟨3,4,.positive⟩,
    ⟨1,3,.positive⟩, ⟨0,4,.positive⟩, ⟨2,4,.positive⟩, ⟨1,3,.negative⟩], [.trim 2]⟩,
  ⟨[p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, p 0, m 1, m 3, m 3, p 2, m 3], [p 2, p 1, m 2, p 3, p 2, p 1, p 0,
    m 1, m 2, m 3, p 3, p 2, m 3, p 1, p 0, m 1, p 3, p 2, m 3], [⟨1,2,.negative⟩, ⟨1,2,.negative⟩,
    ⟨0,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,4,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩,
    ⟨3,4,.positive⟩, ⟨2,4,.positive⟩], [.rewrite 2 [⟨0,1,.negative⟩, ⟨1,3,.negative⟩], .trim 0, .turn 2 0]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 3, m 3], [p 3, m 2, m 3, m 0, m 3, p 3, p 2,
    m 1, m 2, m 3, m 1, p 2, m 1, m 2, p 3, p 2, p 1, m 0, m 1, m 2, m 3, p 3, p 2, p 1, m 0, m 1, m 2, m 3, m
    0, p 2, m 1, m 2], [⟨0,1,.negative⟩, ⟨2,4,.positive⟩, ⟨2,4,.positive⟩, ⟨2,3,.positive⟩, ⟨2,3,.positive⟩,
    ⟨0,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨3,4,.negative⟩], [.stabilize 2
    .negative, .rewrite 8 [⟨0,1,.negative⟩, ⟨3,4,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩],
    .rewrite 6 [⟨1,2,.negative⟩, ⟨0,3,.positive⟩], .rewrite 2 [⟨0,1,.negative⟩, ⟨2,4,.negative⟩], .rewrite 10
    [⟨0,1,.negative⟩, ⟨1,3,.positive⟩], .trim 5, .rewrite 9 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 8
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1
    [⟨3,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨1,2,.negative⟩, ⟨0,2,.negative⟩], .rewrite 1
    [⟨0,1,.negative⟩, ⟨1,2,.negative⟩], .trim 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, m 3, p 2, m 1, m 0, m 0, p 1, m 3, p 2, m 1], [p 3, p 2, m 3, p 1, p 2, p 1, m 2,
    p 3, p 2, p 1, p 0, m 1, m 2, m 3, p 3, p 0, p 2, p 1, m 2, p 3, p 1, p 2], [⟨2,4,.positive⟩,
    ⟨0,3,.negative⟩, ⟨0,1,.negative⟩, ⟨1,4,.positive⟩, ⟨3,4,.negative⟩, ⟨0,2,.negative⟩, ⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩, ⟨2,4,.positive⟩, ⟨1,2,.positive⟩], [.stabilize 0 .negative, .rewrite 2 [⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩, ⟨3,4,.negative⟩], .rewrite 3 [⟨0,1,.negative⟩,
    ⟨1,2,.negative⟩], .trim 5, .rewrite 8 [⟨1,2,.positive⟩, ⟨1,4,.positive⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨1,4,.positive⟩], .rewrite 0 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨0,2,.negative⟩,
    ⟨1,2,.positive⟩], .turn 0 9, .rewrite 2 [⟨2,4,.positive⟩, ⟨1,2,.positive⟩], .turn 0 8, .rewrite 3
    [⟨3,4,.negative⟩, ⟨1,2,.positive⟩], .turn 0 7, .rewrite 4 [⟨3,4,.negative⟩, ⟨1,2,.positive⟩], .turn 0 6,
    .rewrite 5 [⟨0,2,.negative⟩, ⟨1,2,.positive⟩], .turn 0 5, .rewrite 6 [], .rewrite 0 [⟨2,3,.positive⟩,
    ⟨1,3,.negative⟩], .trim 1]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem initialCases_checked : initialCases.all Case.check = true := by decide +kernel

private def furtherCases : List Case := [
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, m 3, p 2, m 3, m 3, m 2, p 1, m 2, p 3], [p 2, p 3, p 2, p 1, p 0, m
    1, m 2, m 3, p 2, p 0, p 3, p 2, p 1, m 2, p 3], [⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.positive⟩,
    ⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩], [.turn 0 4, .rewrite 0 [⟨0,2,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 5, .rewrite 2 [], .turn 1
    0]⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 2, m 3, m 3, m 2, m 2, p 1, p 3, m 2, p 3], [p 2, p 3, p 2, p 1, p 0, m
    1, m 2, m 3, p 2, p 0, p 3, p 2, p 1, m 2, p 3], [⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.positive⟩,
    ⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩], [.turn 0 4, .rewrite 0 [⟨0,2,.positive⟩,
    ⟨3,4,.positive⟩], .rewrite 1 [⟨1,4,.negative⟩, ⟨3,4,.positive⟩], .turn 0 5, .rewrite 2 [], .turn 1
    0]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, p 2, m 3, m 3, m 3, p 2, m 1, m 3, m 2], [p 3, p 2, p 1, m 0, m 1, m
    2, m 3, m 0, m 1, m 0, m 1, m 3, m 0, m 1, m 2], [⟨0,4,.negative⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩,
    ⟨0,1,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨0,1,.negative⟩,
    ⟨3,4,.negative⟩, ⟨2,4,.positive⟩], [.rewrite 8 [⟨2,3,.positive⟩, ⟨3,4,.negative⟩], .rewrite 7
    [⟨0,1,.negative⟩, ⟨2,4,.negative⟩], .rewrite 1 [⟨0,1,.negative⟩, ⟨2,4,.negative⟩], .rewrite 1
    [⟨3,4,.positive⟩, ⟨2,4,.negative⟩], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, p 2, m 3, p 2, m 1, m 3, m 3, m 3, m 2], [p 2, p 1, m 2, p 3, p 2, p
    1, p 0, m 1, m 2, m 3, p 3], [⟨0,1,.negative⟩, ⟨1,4,.positive⟩, ⟨1,3,.positive⟩, ⟨1,3,.positive⟩,
    ⟨1,3,.positive⟩, ⟨0,3,.positive⟩, ⟨1,2,.negative⟩, ⟨2,4,.negative⟩, ⟨1,2,.negative⟩,
    ⟨2,4,.negative⟩], [.rewrite 5 [⟨1,2,.negative⟩, ⟨0,3,.positive⟩], .rewrite 9 [⟨1,2,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 9 [⟨1,2,.negative⟩, ⟨2,3,.positive⟩], .rewrite 9 [⟨1,2,.negative⟩,
    ⟨2,3,.positive⟩], .rewrite 6 [⟨1,4,.negative⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨1,4,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 3 [⟨0,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 9 [⟨0,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨0,1,.positive⟩,
    ⟨1,4,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 3, m 3, p 2, m 3, p 2], [p 3, p 2, m 3, p 2],
    [⟨1,4,.negative⟩, ⟨0,2,.negative⟩, ⟨0,4,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.negative⟩,
    ⟨0,4,.positive⟩, ⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,4,.positive⟩, ⟨0,2,.positive⟩], [.trim 1,
    .rewrite 8 [], .turn 2 0]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, m 3, m 3, m 3, p 2], [m 0, m 1, m 0, m 2, p 3, m
    2, m 3, m 0, m 2], [⟨0,2,.negative⟩, ⟨0,1,.positive⟩, ⟨0,1,.positive⟩, ⟨1,2,.positive⟩,
    ⟨2,3,.positive⟩, ⟨1,3,.positive⟩, ⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨0,1,.negative⟩,
    ⟨1,3,.negative⟩], [.rewrite 0 [⟨1,2,.positive⟩, ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩,
    ⟨0,2,.negative⟩], .rewrite 1 [⟨1,2,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨0,1,.negative⟩], .rewrite 6 [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,3,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨1,2,.negative⟩], .trim 4]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, p 3, m 2, p 3, m 2, m 2, m 2, p 1, m 2], [p 2, p 3, p 2, p 1, p 0, m
    1, m 2, m 3, p 3, p 0, p 2, p 1, m 2], [⟨1,3,.negative⟩, ⟨0,2,.negative⟩, ⟨0,3,.negative⟩,
    ⟨2,3,.negative⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨2,3,.positive⟩, ⟨0,4,.positive⟩,
    ⟨3,4,.positive⟩, ⟨0,2,.positive⟩], [.trim 1, .rewrite 6 [⟨2,3,.positive⟩, ⟨0,2,.positive⟩]]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 3, m 3, m 3, p 2, p 1, m 3, p 2, m 1], [p 3, p 2, p 1, p 0, m 1, m
    2, p 3, p 0, p 1, p 2], [⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨0,4,.negative⟩,
    ⟨2,4,.positive⟩, ⟨1,2,.positive⟩, ⟨2,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.positive⟩,
    ⟨0,4,.positive⟩], [.rewrite 6 [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .rewrite 8 [⟨1,2,.positive⟩,
    ⟨1,4,.positive⟩], .rewrite 9 [⟨1,2,.positive⟩, ⟨0,4,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩,
    ⟨0,1,.negative⟩], .trim 3, .turn 0 7, .rewrite 0 [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .turn 0 8, .rewrite 2 []]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 3, p 2, p 1, m 3, m 3, m 3, p 2, m 1], [p 3, p 2, p 0, p 3, p 2, p
    1, p 0, m 1, m 2, p 3, p 0, p 1, p 2], [⟨1,4,.negative⟩, ⟨1,4,.negative⟩, ⟨0,1,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,3,.positive⟩, ⟨3,4,.positive⟩, ⟨1,3,.positive⟩, ⟨3,4,.positive⟩,
    ⟨0,2,.positive⟩, ⟨1,4,.negative⟩], [.trim 2, .rewrite 3 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite
    8 [⟨2,3,.positive⟩, ⟨1,2,.negative⟩]]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 3, m 3, p 2, p 1, m 3, p 2, m 1, m 3], [p 3, p 2, p 1, p 0, m 1, m
    2, p 0, p 1, p 3, p 2, m 3], [⟨0,2,.negative⟩, ⟨1,2,.negative⟩, ⟨0,1,.negative⟩, ⟨0,4,.negative⟩,
    ⟨2,4,.positive⟩, ⟨1,2,.positive⟩, ⟨2,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,3,.positive⟩,
    ⟨0,4,.positive⟩], [.rewrite 6 [⟨0,2,.positive⟩, ⟨0,4,.positive⟩], .rewrite 8 [⟨1,2,.positive⟩,
    ⟨1,4,.positive⟩], .rewrite 9 [⟨1,2,.positive⟩, ⟨0,4,.negative⟩], .rewrite 1 [⟨1,4,.positive⟩,
    ⟨0,1,.negative⟩], .trim 3, .turn 0 7, .rewrite 0 [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,2,.positive⟩], .turn 0 8, .rewrite 2 []]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, m 3, m 2, p 1, p 0, m 2, p 1, m 3, p 2], [], [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨0,3,.positive⟩, ⟨0,3,.positive⟩, ⟨0,3,.positive⟩,
    ⟨0,2,.positive⟩, ⟨1,3,.negative⟩, ⟨3,4,.negative⟩, ⟨2,3,.positive⟩], [.rewrite 2 [⟨0,2,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩, ⟨2,3,.negative⟩], .rewrite 1 [⟨0,2,.positive⟩,
    ⟨2,3,.negative⟩], .rewrite 7 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨0,1,.positive⟩, ⟨1,2,.negative⟩], .rewrite 2 [⟨3,4,.negative⟩,
    ⟨1,4,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨1,4,.negative⟩], .rewrite 8 [⟨3,4,.negative⟩,
    ⟨1,2,.negative⟩], .rewrite 1 [⟨1,3,.positive⟩, ⟨1,2,.negative⟩], .trim 2]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, p 2, m 1, m 0, p 3, m 2, m 1, p 3, p 2], [p 2, p 1, m 2, p 0, p 1, p
    3, p 2, p 1, p 0, m 1, m 2, m 3, p 2, p 0, p 1, p 2, p 3, p 3, p 2, m 3], [⟨2,3,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,3,.positive⟩, ⟨0,1,.positive⟩], []⟩,
  ⟨[p 0, p 0, p 0, m 1, p 0, p 0, m 2, m 1, m 0, m 3, p 2, m 1, m 3, p 2], [p 3, p 2, p 1, m 2, m 3, p
    3, p 2, p 1, m 2, m 3, p 1, p 3, p 2, m 3, p 2], [⟨1,2,.negative⟩, ⟨2,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨1,4,.positive⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩, ⟨3,4,.positive⟩, ⟨3,4,.positive⟩], [.rewrite 3
    [⟨1,2,.negative⟩, ⟨2,4,.positive⟩], .turn 4 0]⟩,
  ⟨[p 0, p 0, p 0, p 1, m 0, m 0, m 2, m 1, m 0, m 3, p 2, m 1, m 3, p 2], [p 1, p 3, p 2, m 3, p 2],
    [⟨2,3,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩, ⟨1,4,.negative⟩,
    ⟨3,4,.positive⟩, ⟨1,4,.positive⟩, ⟨1,3,.positive⟩], [.trim 0, .turn 2 0]⟩,
  ⟨[p 0, p 0, p 0, p 1, p 0, p 0, m 2, m 1, m 0, p 3, m 2, m 1, p 3, m 2], [p 2, m 1, m 2, p 2, m 1, m
    2, m 2, m 3, p 3, p 2, m 1, m 2, m 3, p 3, m 2, m 3, p 3, p 2, m 1, m 2, m 3, p 3, p 2, p 1, m 0, m
    1, m 2, m 3, m 0, m 1], [⟨0,3,.positive⟩, ⟨3,4,.positive⟩, ⟨0,2,.positive⟩, ⟨1,4,.negative⟩], [.turn
    2 0]⟩,
  ⟨[p 0, p 0, p 0, m 1, m 0, m 0, m 2, p 1, p 0, m 2, p 1, m 3, p 2, m 3], [p 3, p 0, p 1, p 3, p 2, p
    1, p 0, m 1, m 2, m 3, p 3, p 2, m 3], [⟨2,4,.negative⟩, ⟨1,4,.negative⟩, ⟨1,2,.negative⟩,
    ⟨2,4,.negative⟩, ⟨0,1,.negative⟩, ⟨2,4,.negative⟩, ⟨2,3,.positive⟩, ⟨1,2,.positive⟩,
    ⟨1,3,.positive⟩, ⟨1,3,.positive⟩, ⟨1,2,.positive⟩, ⟨0,3,.positive⟩], [.rewrite 0 [⟨1,2,.negative⟩,
    ⟨2,4,.negative⟩], .rewrite 7 [⟨2,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [⟨2,3,.positive⟩,
    ⟨1,2,.positive⟩], .rewrite 2 [⟨0,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 1 [], .rewrite 2
    [⟨0,1,.negative⟩, ⟨2,4,.negative⟩], .rewrite 2 [⟨3,4,.positive⟩, ⟨2,4,.negative⟩], .rewrite 9
    [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 9 [⟨3,4,.positive⟩, ⟨0,1,.negative⟩], .rewrite 9
    [⟨3,4,.positive⟩, ⟨1,2,.negative⟩], .rewrite 9 [⟨3,4,.positive⟩, ⟨2,3,.negative⟩], .rewrite 3
    [⟨2,3,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,4,.negative⟩, ⟨0,1,.negative⟩], .rewrite 1
    [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 1 [⟨2,3,.positive⟩, ⟨0,1,.negative⟩], .rewrite 2
    [⟨0,3,.positive⟩, ⟨1,2,.positive⟩], .rewrite 9 [⟨0,3,.positive⟩, ⟨1,3,.negative⟩], .trim 0]⟩,
  ⟨[p 0, p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 0, m 3, p 2, m 1, m 3, p 2], [p 1, p 3, p 2, m 3, p 2],
    [⟨2,3,.negative⟩, ⟨3,4,.negative⟩, ⟨1,2,.negative⟩, ⟨0,3,.negative⟩, ⟨3,4,.positive⟩,
    ⟨3,4,.positive⟩, ⟨3,4,.positive⟩, ⟨1,4,.positive⟩], [.trim 0]⟩
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem furtherCases_checked : furtherCases.all Case.check = true := by decide +kernel

private def cases : List Case := initialCases ++ furtherCases

private theorem cases_checked : cases.all Case.check = true := by
  rw [cases, List.all_append, initialCases_checked, furtherCases_checked]
  rfl

private def words : List (BraidWord 4) := cases.map Case.source

def signings : List Braid := words.map fun w => ⟨4,w⟩

theorem detects (b : Braid) (listed : b ∈ signings)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) : IsUnknot b := by
  rw [signings,words,List.map_map] at listed
  obtain ⟨recipe,member,rfl⟩ := List.mem_map.mp listed
  have checked := List.all_eq_true.mp cases_checked recipe member
  obtain ⟨target,move,reached⟩ := BandMarkovReplay.checkFrom_sound checked
  exact move.trans (detects_at_shorteningTarget target reached (isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit))

/-- Verify that each code names a word in one of the checked replay tables. -/
def checkCodes (replays : ShorteningTable 4) (entries : List (List Nat × List Nat)) : Bool :=
  let codes := (replays.map fun entry => replayWordCode entry.1) ++ words.map replayWordCode
  (entries.map Prod.snd).flatten.all codes.contains

/-- Check the five-strand order against only the replay codes indexed by that order. -/
def checkOrder (hints : List Nat → List LoweringHint) (entries : List (List Nat × List Nat))
    (r : List Nat) : Bool :=
  match entries.lookup r with
  | none => checkFivePackedOrderWith hints (fun _ => false) r
  | some codes => checkFivePackedOrderWith hints (fun w => codes.contains (replayWordCode w)) r

theorem detects_of_checkOrder {hints : List Nat → List LoweringHint}
    {replays : ShorteningTable 4} {entries : List (List Nat × List Nat)} {r : List Nat}
    (validReplays : checkReplayTableFor shorteningTarget replays = true)
    (validCodes : checkCodes replays entries = true) (checked : checkOrder hints entries r = true)
    {w : BraidWord 4} (eligible : w ∈ signedPackedCandidates 4 r (hints r))
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  have hit : ((entries.lookup r).getD []).contains (replayWordCode w) = true := by
    cases found : entries.lookup r with
    | none =>
      have reject : checkFivePackedOrderWith hints (fun _ => false) r = true := by
        simpa only [checkOrder,found] using checked
      cases covered_of_fivePackedOrderCheck reject eligible
    | some codes =>
      have accept : checkFivePackedOrderWith hints (fun v => codes.contains (replayWordCode v)) r = true := by
        simpa only [checkOrder,found] using checked
      exact covered_of_fivePackedOrderCheck accept eligible
  have indexed := mem_of_orderCodeLookup entries _ rfl r _ hit
  have certified := List.contains_iff_mem.mp (List.all_eq_true.mp validCodes _ indexed)
  rcases List.mem_append.mp certified with direct | band
  · exact listedReplay_sound shorteningTarget detects_at_shorteningTarget replays validReplays w
      (listedShortening_of_code direct) knot unit
  · obtain ⟨source,member,same⟩ := List.mem_map.mp band
    have sameWord := replayWordCode_injective same
    subst source
    exact detects _ (List.mem_map_of_mem member) knot unit

end Jones.FourteenCrossing.FiveBandCases
