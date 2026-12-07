import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier5243.Routes

namespace Jones.FourteenCrossing.FiveFrontier5243

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, m 1, m 0, p 2, m 3, p 2, m 3, m 3, m 2, p 1, m 2], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0
    0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 2, m 3, m 3, p 2, p 1, m 3, p 2], [.flype 8 2 4 false, .flype 6 4 5
    true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 0, .braid 4 4 4], .fixed 4 [.cycle 6, .braid 0
    0 3], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 2, m 3, p 2, p 1, m 3, m 3, p 2], [.flype 0 4 5 true, .fixed 4
    [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 0, .braid 4 4 4], .fixed 4 [.cycle 6, .braid 0 0 3], .fixed 4
    [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 2, m 3, p 2, m 3, m 3, p 2], [.fixed 4 [.cycle 8, .braid 0 0 0],
    .flype 2 3 12 false, .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1
    1], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 2, m 2, p 3, m 2, p 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed
    4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, m 2, m 2, p 3, p 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 2 2
    2], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, m 0, m 2, m 1, m 3, m 2, m 2, m 2, p 3, p 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 2 2 2], .fixed 4 [.cycle 4, .braid 0 3 4], .fixed 4
    [.cycle 12, .braid 1 1 1], .trim 1 false]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, p 2, p 1, p 3, m 2, m 2, m 2, m 3, m 3], [.flype 0 4 5 true, .fixed 4
    [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed
    4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, p 0, p 2, m 1, p 3, m 2, m 2, m 2, m 3, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 2 2
    2], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, p 2, m 1, p 3, m 2, m 2, m 2, m 3, m 3], [.fixed 4 [.cycle 3, .braid 0 0 0],
    .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 2 2
    2], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

def profile : List Nat := [5, 2, 4, 3]

def kept : List (List Nat) := [
  [0, 0, 0, 1, 0, 0, 2, 3, 2, 3, 3, 2, 1, 2],
  [0, 0, 0, 1, 0, 0, 2, 2, 3, 3, 2, 1, 3, 2],
  [0, 0, 0, 1, 0, 0, 2, 2, 3, 2, 1, 3, 3, 2],
  [0, 0, 0, 1, 0, 0, 2, 2, 3, 3, 2, 1, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 2, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 2, 3, 2, 1, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 2, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 3, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 2, 3, 2, 3, 3, 2],
  [0, 0, 0, 1, 0, 0, 2, 1, 2, 3, 3, 2, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 2, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 2, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 2, 3, 2, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 2, 2, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 3, 2, 3, 3, 2, 1, 2],
  [0, 0, 0, 0, 1, 0, 2, 2, 3, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 2, 2, 3, 3, 2, 1, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 2, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 3, 2, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 2, 2, 3, 2, 3, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true :=
  paths0_checked

def replayCodes : List (List Nat × List Nat) := [
  ([0, 0, 0, 0, 1, 0, 2, 3, 2, 3, 3, 2, 1, 2], [16318019875915]),
  ([0, 0, 0, 0, 1, 0, 2, 2, 3, 3, 2, 1, 3, 2], [15083818297066]),
  ([0, 0, 0, 0, 1, 0, 2, 2, 3, 2, 1, 3, 3, 2], [15232587764842]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 2, 3, 2, 3, 3, 2], [15240623159323]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 3], [19730912720275, 19730917496683]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 3], [19981961197147, 19981965973555, 22806212924746,
    22806217701154, 22806217766764])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier5243
