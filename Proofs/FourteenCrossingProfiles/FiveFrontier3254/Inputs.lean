import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier3254.Routes

namespace Jones.FourteenCrossing.FiveFrontier3254

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, p 3, m 2, p 3, m 2, p 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, m 2, p 3, m 2, p 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, m 2, m 2, p 3, p 3, p 2, m 1, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, m 2, m 2, p 3, p 3, p 2, m 1, p 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, p 2, m 3, m 2, m 2, m 3, m 3, p 2, m 1, p 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, m 2, m 2, m 3, m 3, p 2, m 1, p 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, m 2, m 2, m 3, m 3, p 2, m 1, p 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, m 2, p 3, m 2, m 2, p 3, p 3, m 2, p 1, m 2, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2],
    .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle
    2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 2], .fixed 4 [.cycle 13, .braid 0
    0 0], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, m 2, p 3, p 3, m 2, p 1, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, p 2, m 3, m 2, m 2, m 3, m 3, m 2, p 1, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, p 2, p 3, p 3, p 2, m 1, p 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, p 2, m 3, m 3, p 2, m 1, p 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, m 2, m 3, p 2, p 2, p 3, p 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, p 3, m 2, m 2, p 3, p 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, m 2, m 2, p 3, p 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

private def paths1 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, p 0, p 2, p 3, p 2, p 2, m 3, m 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, p 3, p 2, p 2, m 3, m 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, p 2, m 3, m 3, m 2, p 1, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, p 3, m 2, p 3, p 2, m 1, p 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, m 2, p 3, m 2, p 3, m 2, p 1, m 2, p 3, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2],
    .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 0, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 0 0 3], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 2, p 3, p 3, p 2, m 1, p 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 2, m 3, m 3, p 2, m 1, p 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, p 2, m 3, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, p 1, m 2, m 3, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, p 2, m 1, p 2, p 3, p 3, m 2, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, p 2, p 3, p 3, m 2, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, m 3, m 2, p 1, m 2, p 3, p 3, m 2, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, p 2, m 1, p 2, m 3, m 3, m 2, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, p 1, m 2, m 3, m 3, m 2, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths1_checked : checkReplayTableFor shorteningTarget paths1 = true := by
  decide +kernel

private def paths2 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, p 0, p 2, m 3, m 2, p 1, m 2, m 3, m 3, m 2, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, p 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 2, p 3, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, p 3, p 2, m 1, p 2, p 3, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, m 1, p 2, p 3, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 2, p 3, p 2, m 1, p 2, m 3, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 1, m 3, p 2, p 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, p 1, p 3, m 2, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 2, p 3, m 2, m 1, p 3, m 2, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, m 3, p 2, m 1, m 3, m 2, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, m 2, m 1, p 3, p 2, p 2, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, m 1, p 3, m 2, m 2, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, p 3, m 2, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, p 3, m 2, m 2, p 3, m 2, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1
    true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, p 2, p 3, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths2_checked : checkReplayTableFor shorteningTarget paths2 = true := by
  decide +kernel

private def paths3 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, p 2, p 2, p 3, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 2, m 3, p 2, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, m 2, m 2, m 3, p 2, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, p 2, p 2, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, p 2, p 2, m 3, m 3, p 2, m 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1
    true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 2, p 3, m 2, p 3, m 2, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true]),
  ([p 0, p 0, m 1, p 0, m 2, p 1, m 2, p 3, m 2, p 3, m 2, m 2, p 3, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 2, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 8], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1
    true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths3_checked : checkReplayTableFor shorteningTarget paths3 = true := by
  decide +kernel

def profile : List Nat := [3, 2, 5, 4]

def kept : List (List Nat) := [
  [0, 0, 1, 0, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3],
  [0, 0, 1, 0, 2, 3, 2, 2, 3, 3, 2, 1, 2, 3],
  [0, 0, 1, 0, 2, 2, 3, 2, 3, 2, 1, 3, 2, 3],
  [0, 0, 1, 0, 2, 2, 3, 2, 3, 2, 1, 2, 3, 3],
  [0, 0, 1, 0, 2, 2, 3, 3, 2, 1, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2, 3],
  [0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 2, 3, 3, 2, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 2, 2, 3, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0 ++ paths1 ++ paths2 ++ paths3

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  simp only [paths, checkReplayTableFor_append, paths0_checked, paths1_checked, paths2_checked, paths3_checked]
  rfl

def replayCodes : List (List Nat × List Nat) := [
  ([0, 0, 1, 0, 2, 3, 2, 3, 2, 3, 2, 1, 2, 3], [22147575077620, 22147575078430]),
  ([0, 0, 1, 0, 2, 3, 2, 2, 3, 3, 2, 1, 2, 3], [19351212252580, 19351212311629, 19351642771468,
    19351642772278, 19351642778758, 19605747513124, 19605747572173, 19606178032822, 21893072825548,
    21893503227148, 22147608086092, 22147613341372, 22147613342182, 22148038487692, 22148038494172,
    22148038494982]),
  ([0, 0, 1, 0, 2, 2, 3, 2, 3, 2, 1, 2, 3, 3], [19943191232164, 19971472927132]),
  ([0, 0, 1, 0, 2, 2, 3, 3, 2, 1, 2, 3, 2, 3], [19726541868340, 19726547117140]),
  ([0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 3, 2, 2, 3], [19393344895060, 19393344954109, 19393383748573,
    19703281286260, 19703281345309, 19703320139773, 19707155543638, 19707194279782, 19707194338102,
    21935210716828, 22245147108028, 22245147114508, 22245147172828, 22249021312837]),
  ([0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 2, 3, 2, 3], [19727043135301, 19730869976332, 19730874759220,
    19730917333630, 22017817912429, 22021692110758]),
  ([0, 0, 1, 0, 2, 1, 2, 3, 3, 2, 2, 3, 2, 3], [19730888399620, 19730888877844]),
  ([0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 3, 2, 3], [19731181755052, 19731181761613, 22018947040846,
    22018947047407]),
  ([0, 0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 3, 2, 3], [22028205805948, 22028206284172]),
  ([0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 2, 2, 3, 3], [19982281250260, 19982281728484])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3254
