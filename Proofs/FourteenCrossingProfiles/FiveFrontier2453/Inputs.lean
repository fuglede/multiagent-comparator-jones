import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier2453.Routes

namespace Jones.FourteenCrossing.FiveFrontier2453

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, m 1, p 0, m 1, m 2, m 3, p 2, p 1, m 3, p 2, p 2, p 3, p 2, m 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, m 3, p 2, p 1, m 3, m 2, m 2, p 3, p 2, m 1], [.fixed 4 [.cycle 10, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, p 3, m 2, p 1, p 3, m 2, m 2, p 3, m 2, m 1], [.fixed 4 [.cycle 4, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 5], .fixed 4 [.cycle 7, .braid 0 0 1], .flype 3 2 5 false, .fixed 4 [.cycle
    13, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle
    2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 3, p 2, p 2, p 3, p 2, p 2, m 1, p 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, m 1, p 3, p 2, p 2, p 3, p 2, p 2, m 1, m 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 2, m 2, p 3, p 2, p 2, m 1, m 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 2, p 3, m 2, m 2, m 1, m 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, p 2, p 1, p 1, m 3, m 2, m 2, p 3, p 2, m 1, p 2, p 3], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, m 2, m 2, p 3, p 2, p 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 2, p 3, m 2, m 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, p 2, m 1, p 3, m 2, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, m 3, p 2, p 2, m 1, p 3, p 2, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 3, m 2, m 2, p 1, m 3, p 2, m 3, p 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 3, p 2, p 2, p 1, m 3, p 2, m 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 1, m 2, m 3, p 2, p 1, m 3, p 2, p 2, p 3, p 2], [.fixed 4 [.cycle 11, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

private def paths1 : ShorteningTable 4 := [
  ([p 0, m 1, p 0, m 1, m 1, p 2, m 3, p 2, p 1, m 3, m 2, m 2, p 3, p 2], [.fixed 4 [.cycle 11, .braid 0 0
    0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 3, m 2, p 1, p 3, m 2, m 2, p 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 5], .fixed 4 [.cycle 7, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 9], .trim 1 true]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 3, m 2, p 1, m 2, p 3, m 2, p 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 7, .braid 0 0 5], .fixed 4 [.cycle 7, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0],
    .fixed 4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 9], .trim 1 true]),
  ([p 0, m 1, p 0, m 1, m 1, m 2, m 3, p 2, m 1, p 2, p 3, p 2, p 2, p 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 3, m 2, p 1, m 2, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 1, m 3, m 2, m 2, p 3, p 2, p 2, p 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, m 3, m 2, m 2, p 3, p 2, p 2, p 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 1, m 3, m 2, m 2, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, m 3, m 2, m 2, m 3, p 2, p 2, p 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 1, p 3, p 2, p 2, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, p 3, p 2, p 2, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 1, p 3, p 2, p 2, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 2, p 1, p 1, p 3, p 2, p 2, m 3, m 2, m 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, m 2, m 1, m 3, p 2, p 2, p 3, p 2, p 2, p 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, m 2, m 1, p 3, p 2, p 2, p 3, p 2, p 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths1_checked : checkReplayTableFor shorteningTarget paths1 = true := by
  decide +kernel

private def paths2 : ShorteningTable 4 := [
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 1, m 3, m 2, m 2, p 3, p 2, p 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, m 1, p 2, p 1, m 3, p 2, p 2, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 9, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths2_checked : checkReplayTableFor shorteningTarget paths2 = true := by
  decide +kernel

def profile : List Nat := [2, 4, 5, 3]

def kept : List (List Nat) := [
  [0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 2, 3, 2, 1],
  [0, 1, 0, 1, 2, 1, 3, 2, 2, 3, 2, 2, 1, 3],
  [0, 1, 0, 1, 2, 2, 3, 2, 2, 1, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 2, 2, 1, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 2, 1, 3, 2, 2, 1, 3, 2, 3],
  [0, 1, 0, 2, 1, 1, 3, 2, 2, 3, 2, 1, 2, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 2, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 1, 2, 2, 3, 2, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 2, 1, 3, 2, 1, 3, 2, 2, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 2, 1, 3, 2, 3, 2],
  [0, 1, 0, 1, 2, 1, 3, 2, 2, 1, 3, 2, 2, 3],
  [0, 1, 0, 1, 1, 2, 3, 2, 3, 2, 1, 2, 3, 2],
  [0, 1, 0, 1, 1, 2, 3, 2, 2, 1, 3, 2, 3, 2],
  [0, 1, 0, 1, 1, 2, 2, 3, 2, 1, 2, 3, 2, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 2, 2, 2, 3],
  [0, 1, 0, 1, 1, 2, 3, 2, 1, 3, 2, 2, 3, 2],
  [0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2],
  [0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 3, 2, 2, 3],
  [0, 1, 0, 1, 2, 1, 1, 3, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 1, 1, 2, 1, 3, 2, 2, 3, 2, 2, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0 ++ paths1 ++ paths2

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  simp only [paths, checkReplayTableFor_append, paths0_checked, paths1_checked, paths2_checked]
  rfl

def replayCodes : List (List Nat × List Nat) := [
  ([0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 2, 3, 2, 1], [11819011332106, 11822885530435, 12105272492587]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 2, 3, 2, 2, 1, 3], [19100073786274, 19100461200202, 21641939083162,
    21641987378683, 21642326497090, 21676807393003]),
  ([0, 1, 0, 2, 1, 1, 3, 2, 2, 3, 2, 1, 2, 3], [19351170014833]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 2, 2, 1, 3, 2, 3], [22014250166530]),
  ([0, 1, 0, 1, 1, 2, 2, 3, 2, 2, 1, 3, 2, 3], [22010772528163, 22011202404883]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 2, 1, 3, 2, 2, 3], [19702124629129, 19702125160570, 19705224052090,
    21930180399370, 21933279290890, 21933279822331]),
  ([0, 1, 0, 1, 1, 2, 3, 2, 3, 2, 1, 2, 3, 2], [14887741259323]),
  ([0, 1, 0, 1, 1, 2, 3, 2, 2, 1, 3, 2, 3, 2], [14900483088739, 15155018290963, 17696836289602]),
  ([0, 1, 0, 1, 1, 2, 3, 2, 1, 3, 2, 2, 3, 2], [14863932171082, 14898799956043, 17440282615411]),
  ([0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 3, 2, 3, 2], [17443381979323]),
  ([0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 3, 2, 2, 3], [19388659108834, 19392145834186, 19392494459482]),
  ([0, 1, 0, 1, 2, 1, 1, 3, 2, 2, 3, 2, 2, 3], [19389144143881, 19389144150442, 19392630928282,
    19392630934843, 22244385318121, 22244385324682, 22247872102522, 22247872109083]),
  ([0, 1, 0, 1, 1, 2, 1, 3, 2, 2, 3, 2, 2, 3], [19388714378698, 19392201104050, 21930575424058,
    21931010083747, 21934062149410, 22244390212627])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2453
