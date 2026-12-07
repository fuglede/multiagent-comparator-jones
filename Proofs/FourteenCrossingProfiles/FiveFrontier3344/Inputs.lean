import Proofs.FourteenCrossingCertifiedCases
import Proofs.FourteenCrossingFiveFrontierBatches
import Proofs.FourteenCrossingProfiles.FiveFrontier3344.Routes

namespace Jones.FourteenCrossing.FiveFrontier3344

open AdjacentProjection ThirteenCrossing

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths0 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, m 3, p 2, m 1, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, m 3, p 2, m 1, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 3, p 2, p 1, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, m 3, p 2, m 1, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, p 3, m 2, m 2, m 1, p 3, p 3, m 2, p 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, m 2, m 2, m 1, p 3, p 3, m 2, p 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, m 2, m 2, m 1, p 3, p 3, m 2, p 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, p 3, m 2, m 2, p 1, p 3, p 3, m 2, m 1, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, m 2, m 2, p 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, m 2, m 2, p 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, p 3, m 2, m 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, p 0, m 2, m 3, m 2, m 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, m 2, m 2, m 1, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 2, p 3, p 2, p 2, m 1, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, p 2, m 1, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths0_checked : checkReplayTableFor shorteningTarget paths0 = true := by
  decide +kernel

private def paths1 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, p 2, m 1, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, p 2, p 2, m 1, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 2, p 3, p 2, p 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, p 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, p 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, p 0, p 2, p 3, m 2, m 2, p 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, p 0, p 1, p 0, p 2, p 3, p 2, p 2, m 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, p 2, m 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, m 2, m 3, p 2, p 2, m 1, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, m 3, p 2, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, m 2, p 1, m 2, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 3, m 2, p 1, m 2, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, p 0, p 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths1_checked : checkReplayTableFor shorteningTarget paths1 = true := by
  decide +kernel

private def paths2 : ShorteningTable 4 := [
  ([p 0, p 0, m 1, m 0, p 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, m 2, m 3, p 2, m 1, p 2, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 3, m 2, m 2, p 3, m 2, p 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 3, p 3, m 2, m 2, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 3, p 3, m 2, m 2, p 3, m 2, m 1, p 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 3, m 2, m 2, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, p 0, m 2, m 1, p 3, p 3, m 2, m 2, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, p 2, p 2, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 3, p 2, p 2, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 2, m 2, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, m 3, m 2, m 2, p 3, p 3, m 2, m 1, p 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, m 2, m 1, p 3, p 2, p 2, m 3, m 3, p 2, p 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, p 1, p 3, p 2, p 2, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, p 1, m 0, m 2, p 1, p 3, p 2, p 2, m 3, m 3, p 2, m 1, m 3], [.flype 0 2 3 true, .fixed 4
    [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, p 3, p 2, p 2, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths2_checked : checkReplayTableFor shorteningTarget paths2 = true := by
  decide +kernel

private def paths3 : ShorteningTable 4 := [
  ([p 0, p 0, p 1, p 0, m 2, m 1, p 3, p 2, p 2, m 3, m 3, p 2, m 1, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, m 1, m 0, p 2, p 3, m 2, p 3, m 2, m 1, m 1, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 1, m 2, m 3, m 2, m 2, m 1, p 3, p 3, m 2, p 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, m 1, p 0, m 1, p 2, p 3, m 2, m 2, p 1, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, p 3, p 2, p 2, m 1, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, p 1, m 0, p 2, p 3, m 2, m 1, m 1, p 3, m 2, p 3, m 2, p 3], [.fixed 4 [.cycle 3, .braid 1 1 1],
    .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 1, m 0, p 1, p 2, p 3, p 2, m 1, p 2, m 3, m 3, p 2, m 3], [.fixed 4 [.cycle 5, .braid 0 0 0],
    .fixed 4 [.cycle 8, .cancel 0 5]]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, p 3, m 2, p 3, p 3, m 2, m 2, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 12, .braid 1 1 1], .trim 1 true]),
  ([p 0, p 0, m 1, m 0, p 2, m 1, m 1, m 3, p 2, m 3, p 2, p 2, m 3, m 3], [.fixed 4 [.cycle 1, .braid 0 0 0],
    .fixed 4 [.cycle 11, .braid 2 2 2], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem paths3_checked : checkReplayTableFor shorteningTarget paths3 = true := by
  decide +kernel

def profile : List Nat := [3, 3, 4, 4]

def kept : List (List Nat) := [
  [0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 3, 2, 2, 1, 3, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 1, 3, 2, 3, 2, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 3, 2, 1, 3],
  [0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 1, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 3, 3, 2, 2, 1, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 3, 2, 3, 2, 1, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 2, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 3, 2, 2, 1, 3, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 2, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 1, 0, 2, 3, 2, 1, 1, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 3, 3, 2, 1, 3, 2, 3, 2],
  [0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 3, 2],
  [0, 0, 1, 0, 1, 2, 3, 3, 2, 1, 2, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 3, 2, 1, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 3, 2, 1, 2, 3, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 3, 2, 2, 3],
  [0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 2, 2, 3, 3],
  [0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 2, 2, 3],
  [0, 0, 1, 0, 1, 2, 1, 3, 3, 2, 2, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 2, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 1, 3, 2, 2, 3, 3, 2, 3],
  [0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 2, 2, 3, 3]
]

def hints (order : List Nat) : List LoweringHint := profileHints 4 profile order

def paths : ShorteningTable 4 := paths0 ++ paths1 ++ paths2 ++ paths3

theorem paths_checked : checkReplayTableFor shorteningTarget paths = true := by
  simp only [paths, checkReplayTableFor_append, paths0_checked, paths1_checked, paths2_checked, paths3_checked]
  rfl

def replayCodes : List (List Nat × List Nat) := [
  ([0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 3, 2, 1, 3], [21368821158586, 21368821159396, 21650863275307,
    21651250695067]),
  ([0, 0, 1, 0, 2, 3, 2, 2, 1, 3, 3, 2, 1, 3], [18855959727475, 18855959786443, 18855959786524,
    19138346217154, 19138346276203, 19138346276284, 19138389263146, 19138389322195, 19138389323005,
    21370313380033, 21370313380114, 21370313444914, 21370313445724, 21652699869793, 21652699869874,
    21652699935403, 21652705183555, 21652742915785, 21652742916595, 21652742981395]),
  ([0, 0, 1, 0, 2, 3, 2, 1, 3, 2, 3, 2, 1, 3], [21651748124572]),
  ([0, 0, 1, 0, 2, 3, 2, 1, 2, 3, 3, 2, 1, 3], [19138461067459, 19138461067540, 21370351643785,
    21370351643866, 21652781179537, 21652781180347, 21652781245876]),
  ([0, 0, 1, 0, 2, 1, 3, 3, 2, 2, 3, 2, 1, 3], [18855663537691, 19138093008562, 19138093015042,
    19138093067611, 19138093073362, 21651639415444, 21651639474493]),
  ([0, 0, 1, 0, 2, 1, 3, 2, 2, 3, 3, 2, 1, 3], [19138476184084, 19138476243133, 21370357319131,
    21652786790002, 21652786796482, 21652786849051, 21652786854802]),
  ([0, 0, 1, 0, 2, 3, 2, 3, 2, 1, 1, 3, 2, 3], [19723097651707]),
  ([0, 0, 1, 0, 1, 2, 3, 2, 2, 1, 3, 3, 2, 3], [19733554212571, 22027470343363, 22027809928249]),
  ([0, 0, 1, 0, 2, 3, 2, 1, 1, 3, 2, 3, 2, 3], [19731133039546]),
  ([0, 0, 1, 0, 1, 2, 3, 2, 1, 2, 3, 3, 2, 3], [22028154302017]),
  ([0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 3, 2, 2, 3], [22245203795068]),
  ([0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 2, 2, 3, 3], [22772057396356])
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem replayCodes_checked : FiveBandCases.checkCodes paths replayCodes = true := by
  decide +kernel

end Jones.FourteenCrossing.FiveFrontier3344
