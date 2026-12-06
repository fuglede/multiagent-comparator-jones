import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier4334.Routes

namespace Jones.FourteenCrossing.FiveFrontier4334

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 0, p 3, m 2, m 1, p 3, m 2, p 3, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 1 1], .fixed 4 [.cycle 3, .exposeCycle 2],
    .fixed 4 [.cycle 3, .braid 2 2 2], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 13, .exposeCycle
    1], .fixed 4 [.cycle 0, .braid 0 0 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, p 0, m 3, p 2, p 1, m 3, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 4, .exposeCycle 2], .fixed 4 [.cycle 1, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0
    4], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0
    3]]),
  ([p 0, p 0, p 1, p 0, m 2, p 1, m 0, m 3, p 2, m 1, m 3, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .exchange 1 8 true, .fixed 4 [.cycle 7, .exposeCycle 2], .fixed 4
    [.cycle 1, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle 2], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed
    4 [.cycle 13, .exposeCycle 1], .fixed 4 [.cycle 0, .braid 0 0 1], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 3, m 3, m 3, p 2, m 1, p 2, m 1, p 3], [.flype 6 3 7 false, .fixed 4
    [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, p 1, m 0, p 2, m 3, m 3, m 3, m 2, p 1, m 2, m 1, p 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 3, m 3, m 3, p 2, m 1, p 2, p 1, m 3], [.flype 6 3 7 false, .fixed 4
    [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, p 3, p 3, p 3, m 2, p 1, m 2, m 1, m 3], [.flype 6 3 7 false, .fixed 4
    [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 3, p 2, p 1, m 3, p 2, p 1, m 3, m 3], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 3, p 2, m 1, m 3, p 2, p 1, m 3, m 3], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, p 1, p 0, m 2, m 3, p 2, p 1, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, m 1, m 0, m 2, m 3, p 2, p 1, m 3, p 2, m 1, m 3, m 3], [.fixed 4 [.cycle 4, .braid 1 1 1],
    .fixed 4 [.cycle 9, .cancel 0 4]]),
  ([p 0, p 0, p 0, p 1, p 0, p 2, m 1, m 3, p 2, m 3, m 3, m 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 3, p 2, m 3, m 3, m 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 3, m 3, m 3, m 2, p 1], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .flype 5 3 12 false, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 4 5
    false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, p 2, m 3, m 3, m 3, p 2, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

private def paths1 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 1, m 0, p 2, p 1, m 3, p 2, m 3, m 3, m 3, m 2, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, p 0, p 2, m 1, m 3, p 2, m 3, m 3, m 3, m 2, m 1], [.flype 0 3 4 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, p 0, p 2, m 1, m 3, m 3, m 3, m 2, p 1, m 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, m 0, p 2, m 1, m 3, m 3, m 3, m 2, p 1, m 2, p 3], [.fixed 4 [.cycle 2, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, m 1, m 3, m 3, p 2, p 1, m 3, p 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 4],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 11, .exposeCycle 3], .fixed 4 [.cycle 2, .braid 0 0
    4], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 3, p 2, p 1, m 3, p 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 4],
    .fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 3 4],
    .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 1, m 3, m 3, p 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed
    4 [.cycle 9, .braid 0 0 3], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 1, m 3, m 3, p 2, m 3], [.flype 0 3 4 true, .fixed 4
    [.cycle 2, .exposeCycle 3], .fixed 4 [.cycle 0, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 0], .fixed
    4 [.cycle 9, .braid 0 0 3], .fixed 4 [.cycle 5, .braid 0 0 5], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed
    4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 3, m 3, m 3, p 2, m 1, m 3, m 2], [.flype 7 3 5 false, .fixed 4
    [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 8, .exposeCycle 6], .fixed 4 [.cycle 5, .braid 0 0 1], .flype
    3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 3, p 2, m 1, m 3, m 3, m 3, m 2], [.fixed 4 [.cycle 6, .braid 0 0 0],
    .fixed 4 [.cycle 8, .exposeCycle 6], .fixed 4 [.cycle 5, .braid 0 0 1], .flype 3 4 5 false, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, m 3, m 3, p 2, m 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 6, .braid 0 0 0], .flype 11 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4
    [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 1, m 0, p 1, m 2, m 1, m 3, p 2, m 3, m 3, m 3, m 2], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .flype 5 3 12 false, .fixed 4 [.cycle 13, .braid 0 0 0], .flype 11 4 5 false, .fixed 4 [.cycle 0, .braid 0
    0 0], .fixed 4 [.cycle 13, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths1_checked : checkReplayTableFor shorteningTarget paths1 = true := by
  decide +kernel

def profile : List Nat := [4, 3, 3, 4]

def kept : List (List Nat) := [
  [0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 1, 0, 2, 3, 2, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 1, 0, 2, 1, 3, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 2, 3, 3, 3, 2, 1, 2, 1, 3],
  [0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 3, 2, 1],
  [0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 2, 1, 2, 3, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 1, 2, 3],
  [0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 2, 1, 2, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 2, 1, 2, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 1, 0, 1, 2, 3, 3, 3, 2, 1, 3, 2],
  [0, 0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 3, 3, 2],
  [0, 0, 0, 1, 0, 1, 2, 3, 3, 3, 2, 1, 2, 3],
  [0, 0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 3, 2, 3, 2],
  [0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 3, 2],
  [0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 3, 2, 3],
  [0, 0, 0, 1, 0, 1, 2, 1, 2, 3, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 1, 2, 1, 2, 3, 2, 3, 3, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0 ++ paths1

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  simp only [paths, checkReplayTableFor_append, paths0_checked, paths1_checked]
  rfl

def replayCodes : List (List Nat × List Nat) := [
  ([0, 0, 1, 0, 2, 1, 0, 3, 2, 1, 3, 2, 3, 3], [19984603653991, 22780579000303, 22780966951423]),
  ([0, 0, 0, 1, 0, 2, 3, 3, 3, 2, 1, 2, 1, 3], [19095955682743, 19124237377711, 21355392027079,
    21666054904687]),
  ([0, 0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 1, 3, 3], [22709197060183, 22709240100343, 22740578112502,
    22740578119792]),
  ([0, 0, 0, 1, 0, 2, 1, 3, 2, 3, 3, 3, 2, 1], [9602472747070, 9602472754360, 9602472812680, 11861909104528,
    12144338050519, 12144338575399]),
  ([0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 1, 2, 3], [19606186333702, 19606186340992]),
  ([0, 0, 0, 1, 0, 2, 1, 3, 3, 2, 1, 3, 2, 3], [22010905309654, 22010905368703]),
  ([0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3, 2, 3], [22027435309567, 22027822139566]),
  ([0, 0, 0, 1, 0, 1, 2, 3, 3, 3, 2, 1, 3, 2], [17657074804888]),
  ([0, 0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 3, 3, 2], [17791380574408]),
  ([0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 3, 2, 3, 2], [17698897085824]),
  ([0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 3, 2], [17791878003184])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier4334
