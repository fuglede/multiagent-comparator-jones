import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier2543.Routes

namespace Jones.FourteenCrossing.FiveFrontier2543

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, m 1, p 0, m 1, m 2, m 1, m 1, p 2, m 3, p 2, p 1, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 1, m 1, p 2, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 11, .cancel 0
    2]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, m 1, m 1, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 11, .exposeCycle 1], .fixed 4 [.cycle 0, .exposeCycle
    2], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 11, .braid 0 0 1], .fixed 4 [.cycle 11, .cancel 0
    2]]),
  ([p 0, m 1, p 0, m 1, p 2, p 1, p 3, p 2, p 1, p 1, m 2, m 3, p 2, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

def profile : List Nat := [2, 5, 4, 3]

def kept : List (List Nat) := [
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 2, 3, 2, 1],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 3, 2, 2, 1, 3],
  [0, 1, 0, 1, 1, 2, 3, 2, 1, 3, 2, 3, 2, 1],
  [0, 1, 0, 1, 1, 2, 3, 2, 1, 2, 3, 2, 1, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 3, 2, 1, 1, 2, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 2, 1, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 2, 1, 1, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 1, 2, 3, 2, 1, 3, 2, 1, 3, 2],
  [0, 1, 0, 1, 1, 2, 2, 1, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 1, 1, 3, 2, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 1, 1, 2, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 2, 1, 2, 3],
  [0, 1, 0, 1, 1, 2, 1, 2, 3, 2, 1, 3, 2, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 1, 3, 2, 2, 3],
  [0, 1, 0, 1, 2, 1, 3, 2, 1, 1, 2, 3, 2, 3],
  [0, 1, 0, 1, 2, 1, 1, 3, 2, 1, 3, 2, 3, 2],
  [0, 1, 0, 1, 1, 2, 1, 3, 2, 1, 3, 2, 3, 2],
  [0, 1, 0, 1, 1, 2, 1, 3, 2, 1, 3, 2, 2, 3],
  [0, 1, 0, 1, 1, 1, 2, 3, 2, 1, 3, 2, 3, 2],
  [0, 1, 0, 1, 1, 1, 2, 3, 2, 1, 2, 3, 2, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  exact paths0_checked

def replayCodes : List (List Nat × List Nat) := [
  ([0, 1, 0, 1, 2, 1, 3, 2, 3, 2, 1, 1, 2, 3], [19346989771369, 19594551463840, 19629419248801,
    19629419255362, 19629767874097, 22171285077130]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 2, 1, 1, 3, 2, 3], [19723045335535]),
  ([0, 1, 0, 1, 2, 1, 1, 2, 3, 2, 1, 3, 2, 3], [22010890934530]),
  ([0, 1, 0, 1, 1, 2, 1, 3, 2, 3, 2, 1, 2, 3], [19351172264527]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 1, 1, 2, 3, 2, 3], [19726489073215, 19729975857616, 22016876016511,
    22020362741863])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier2543
