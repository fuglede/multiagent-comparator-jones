import Proofs.FourteenCrossingFiveBandCases

/-! Five-strand order batches for the 2, 2, 7, 3 profile. -/

namespace Jones.FourteenCrossing.Five2273

open AdjacentProjection ThirteenCrossing

def orders : List (List Nat) := [
  [0, 1, 0, 2, 3, 2, 2, 3, 2, 2, 2, 1, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 2, 1, 2, 3],
  [0, 1, 0, 2, 3, 2, 2, 2, 2, 3, 2, 1, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 2, 3, 2, 1, 2, 3],
  [0, 1, 0, 2, 2, 2, 3, 2, 2, 3, 2, 1, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 1, 2, 3, 2],
  [0, 1, 0, 2, 3, 2, 2, 3, 2, 2, 1, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 1, 2, 2, 3],
  [0, 1, 0, 2, 3, 2, 2, 2, 2, 1, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 2, 1, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 2, 3, 2, 2, 1, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 1, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 3, 2, 2, 3, 2, 1, 2, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 1, 3, 2, 2, 2, 3],
  [0, 1, 0, 2, 3, 2, 2, 2, 1, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 2, 1, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 2, 3, 2, 1, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 3, 2, 2, 1, 3, 2, 2, 2, 3, 2],
  [0, 1, 0, 2, 3, 2, 2, 1, 2, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 3, 2, 2, 1, 3, 2, 2, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 3, 2, 2, 2, 3],
  [0, 1, 0, 2, 3, 2, 2, 1, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 3, 2, 1, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 2, 1, 3, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 2, 3, 2],
  [0, 1, 0, 2, 3, 2, 1, 2, 2, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 2, 2, 3],
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 2, 2, 2, 3],
  [0, 1, 0, 2, 3, 2, 1, 2, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 1, 3, 2, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 2, 1, 2, 3, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 3, 2, 2],
  [0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 2, 3, 2],
  [0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 2, 2, 3, 2],
  [0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 2, 2, 3],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 2, 2, 2, 3],
  [0, 1, 0, 2, 1, 3, 2, 2, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 1, 2, 3, 2, 2, 2, 3, 2, 2, 3],
  [0, 1, 0, 2, 1, 2, 2, 3, 2, 2, 3, 2, 2, 3]
]

private def hintTable : List (List Nat × List LoweringHint) := [
  ([0, 1, 0, 2, 3, 2, 2, 3, 2, 2, 2, 1, 2, 3], [⟨10,0,0,0,4⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 2, 1, 2, 3], [⟨10,0,0,0,4⟩]),
  ([0, 1, 0, 2, 3, 2, 2, 2, 2, 3, 2, 1, 2, 3], [⟨10,0,0,0,4⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 2, 3, 2, 1, 2, 3], [⟨10,0,0,0,4⟩]),
  ([0, 1, 0, 2, 2, 2, 3, 2, 2, 3, 2, 1, 2, 3], [⟨10,0,0,0,4⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 1, 2, 3, 2], [⟨9,0,0,0,5⟩]),
  ([0, 1, 0, 2, 3, 2, 2, 3, 2, 2, 1, 2, 2, 3], [⟨9,0,0,0,5⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 1, 2, 2, 3], [⟨9,0,0,0,5⟩]),
  ([0, 1, 0, 2, 3, 2, 2, 3, 2, 1, 2, 2, 2, 3], [⟨8,0,0,0,6⟩]),
  ([0, 1, 0, 2, 3, 2, 2, 2, 1, 2, 3, 2, 2, 3], [⟨7,0,0,0,7⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 1, 2, 3, 2, 2, 3], [⟨7,0,0,0,7⟩]),
  ([0, 1, 0, 2, 2, 2, 3, 2, 1, 2, 3, 2, 2, 3], [⟨7,0,0,0,7⟩]),
  ([0, 1, 0, 2, 3, 2, 2, 1, 2, 3, 2, 2, 3, 2], [⟨6,0,0,0,8⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 1, 2, 3, 2, 2, 3, 2], [⟨6,0,0,0,8⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 1, 2, 3, 2, 2, 2, 3], [⟨6,0,0,0,8⟩]),
  ([0, 1, 0, 2, 3, 2, 2, 1, 2, 2, 3, 2, 2, 3], [⟨6,0,0,0,8⟩]),
  ([0, 1, 0, 2, 2, 3, 2, 1, 2, 2, 3, 2, 2, 3], [⟨6,0,0,0,8⟩]),
  ([0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 2, 3, 2], [⟨5,0,0,0,9⟩]),
  ([0, 1, 0, 2, 3, 2, 1, 2, 2, 3, 2, 2, 3, 2], [⟨2,1,1,1,3⟩, ⟨5,0,0,0,9⟩]),
  ([0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 2, 2, 3], [⟨5,0,0,0,9⟩]),
  ([0, 1, 0, 2, 3, 2, 1, 2, 2, 2, 3, 2, 2, 3], [⟨2,1,1,1,3⟩, ⟨5,0,0,0,9⟩]),
  ([0, 1, 0, 2, 2, 1, 2, 3, 2, 2, 3, 2, 2, 3], [⟨4,0,0,0,10⟩]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 2, 2, 3, 2], [⟨3,0,0,0,11⟩]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 2, 3, 2, 2, 2, 3], [⟨3,0,0,0,10⟩]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 2, 2, 3, 2, 2, 3], [⟨3,0,0,0,10⟩]),
  ([0, 1, 0, 2, 1, 2, 2, 3, 2, 2, 3, 2, 2, 3], [⟨3,0,0,0,10⟩])
]

def hints := checkedFiveHints hintTable

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := checkedFiveHints_checked _ r

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths : ShorteningTable 4 := [
  ([p 0, m 1, p 0, m 2, m 2, m 3, m 2, m 2, p 3, p 2, m 1, p 2, m 3, p 2],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 2, m 3, p 2, p 2, p 3, p 2, m 1, p 2, p 3, m 2],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 3, m 2, m 2, m 3, p 2, p 2, m 1, p 2, p 2, p 3],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, m 1, p 0, p 2, p 2, p 3, m 2, m 2, m 2, m 1, m 3, p 2, p 2, p 3],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 2, m 2, m 2, p 3, p 2, p 2, m 1, p 3, p 2, p 2, m 3],
   [.fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 1 1 1], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 2, m 2, m 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3, p 2],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, m 1, p 0, m 2, m 2, p 3, p 2, p 2, m 1, p 3, m 2, m 2, m 3, m 2],
   [.fixed 4 [.cycle 11, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 3, m 2, m 2, m 1, p 3, p 2, p 2, p 2, p 3, p 2],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 1, .braid 0 0 1], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, p 2, p 3, m 2, m 2, m 1, p 3, p 2, p 2, p 2, m 3, m 2],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 2, p 3, p 2, p 2, m 1, p 3, m 2, m 2, m 2, m 3, m 2],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, m 2, m 3, p 2, p 2, m 1, p 2, m 3, m 2, m 2, p 3, p 2],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 2]]),
  ([p 0, m 1, p 0, p 2, p 3, p 2, m 1, p 2, m 3, m 2, m 2, m 2, p 3, p 2],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, m 1, p 0, p 2, p 3, p 2, m 1, p 2, p 3, m 2, m 2, m 2, m 3, p 2],
   [.fixed 4 [.cycle 2, .braid 1 1 1], .fixed 4 [.cycle 5, .braid 0 0 0], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, m 1, p 0, p 2, p 2, m 1, m 3, m 2, m 2, p 3, p 2, p 2, p 3, m 2],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, p 2, m 1, m 3, m 2, m 2, m 3, p 2, p 2, p 3, m 2],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, p 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, m 3, m 2],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, p 2, m 1, p 3, p 2, p 2, m 3, m 2, m 2, m 3, m 2],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, p 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, m 2, m 3],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, p 2, m 1, m 3, m 2, m 2, m 2, p 3, p 2, p 2, p 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 3, m 2, m 2, p 3, p 2, p 2, p 3, p 2, p 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 3, m 2, m 2, m 3, p 2, p 2, p 3, p 2, p 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 2, p 3, m 2, m 2, m 3, p 2, p 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 2, m 3, m 2, m 2, m 3, p 2, p 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 2, p 3, p 2, p 2, p 3, m 2, m 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 2, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 2, p 3, p 2, p 2, m 3, m 2, m 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, m 1, m 3, p 2, p 2, p 3, p 2, p 2, m 3, m 2, m 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 3, m 2, m 2, m 3, p 2, p 2, p 2, p 3, p 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, m 1, m 3, m 2, m 2, p 3, p 2, p 2, p 2, p 3, m 2],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 2, p 2, m 3, m 2, m 2, m 3, p 2],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, p 2, m 1, p 3, p 2, p 2, p 2, p 3, m 2, m 2, m 3, m 2],
   [.fixed 4 [.cycle 8, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, m 3, m 2, m 2, m 3, p 2, p 2, p 2, p 2, p 3],
   [.fixed 4 [.cycle 7, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 1, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]]),
  ([p 0, m 1, p 0, m 2, m 1, p 3, p 2, p 2, p 2, p 2, m 3, m 2, m 2, m 3],
   [.fixed 4 [.cycle 9, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 12, .braid 0 0 0], .fixed 4 [.cycle 2, .cancel 0 0]])
]

set_option maxHeartbeats 6000000 in
theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

private def replayCodes : List (List Nat × List Nat) := [
  ([0, 1, 0, 2, 2, 3, 2, 2, 3, 2, 1, 2, 3, 2], [15141888701344, 17401319678782]),
  ([0, 1, 0, 2, 3, 2, 2, 3, 2, 2, 1, 2, 2, 3], [19378255116079]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 2, 1, 3, 2, 2, 3], [19391848352614]),
  ([0, 1, 0, 2, 2, 2, 3, 2, 2, 1, 3, 2, 2, 3], [21930180046534]),
  ([0, 1, 0, 2, 2, 3, 2, 2, 1, 3, 2, 2, 3, 2], [15180883716160, 17722749485440]),
  ([0, 1, 0, 2, 3, 2, 2, 1, 3, 2, 2, 2, 3, 2], [14862936278350, 17687231635870, 17722486310608]),
  ([0, 1, 0, 2, 3, 2, 2, 1, 2, 3, 2, 2, 3, 2], [14898879699895]),
  ([0, 1, 0, 2, 3, 2, 1, 2, 3, 2, 2, 2, 3, 2], [14898238243318, 15180624733078]),
  ([0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 2, 2, 3, 2], [17405544391246, 17405931811735, 17722793410606, 17723180831095]),
  ([0, 1, 0, 2, 2, 1, 3, 2, 2, 3, 2, 2, 2, 3], [22241665994302]),
  ([0, 1, 0, 2, 2, 1, 3, 2, 2, 2, 3, 2, 2, 3], [19389137294926]),
  ([0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 3, 2, 2], [14360848982398, 14360892029119, 14396098873438, 14396141920159, 17185139032798, 17216520033358, 17216520091678]),
  ([0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 2, 3, 2], [14862988982863, 17404811763742]),
  ([0, 1, 0, 2, 1, 3, 2, 2, 2, 3, 2, 2, 3, 2], [15181314111199, 17722792518310]),
  ([0, 1, 0, 2, 1, 3, 2, 2, 3, 2, 2, 2, 2, 3], [19381861566559]),
  ([0, 1, 0, 2, 1, 3, 2, 2, 2, 2, 3, 2, 2, 3], [22247863830559])
]

theorem checkedCodes : FiveBandCases.checkCodes paths replayCodes = true := by decide +kernel

def rejects := FiveBandCases.checkOrder hints replayCodes

def batchOrders (offset : Nat) : List (List Nat) :=
  (orders.drop offset).take (
    if offset = 9 then 1 else if offset = 10 then 1 else
    if offset = 11 then 1 else if offset = 15 then 1 else
    if offset = 16 then 1 else if offset = 17 then 1 else
    if offset = 18 then 1 else if offset = 19 then 2 else
    if offset = 27 then 1 else if offset = 28 then 2 else
    if offset = 33 then 1 else if offset = 34 then 1 else
    if offset = 35 then 1 else 3)

def offsets : List Nat := [0, 3, 6, 9, 10, 11, 12, 15, 16, 17, 18, 19, 21, 24, 27, 28, 30, 33, 34, 35, 36, 39]

theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

end Jones.FourteenCrossing.Five2273
