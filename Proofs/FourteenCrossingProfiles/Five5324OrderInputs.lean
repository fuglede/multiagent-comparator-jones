import Proofs.FourteenCrossingFiveBandCases

/-! Five-strand order batches for the 5, 3, 2, 4 profile. -/

namespace Jones.FourteenCrossing.Five5324

open AdjacentProjection ThirteenCrossing

def orders : List (List Nat) := [
  [0, 0, 0, 1, 3, 3, 2, 1, 0, 0, 1, 3, 2, 3],
  [0, 0, 0, 1, 3, 2, 1, 0, 0, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 1, 0, 0, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 1, 1, 0, 0, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 3, 3, 3, 2, 1, 0, 1, 3, 2],
  [0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 3, 2],
  [0, 0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 3, 3, 2],
  [0, 0, 0, 0, 1, 1, 0, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 1, 0, 0, 3, 3, 3, 2, 1, 3, 2, 1],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 3, 3, 2, 1],
  [0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 3, 2, 1, 3],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 1, 3, 3, 3],
  [0, 0, 0, 1, 0, 0, 3, 3, 3, 2, 1, 1, 3, 2],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 3, 3, 3, 2],
  [0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 2, 1, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 1, 0, 0, 1, 3, 3, 3, 2, 1, 3, 2],
  [0, 0, 0, 1, 0, 0, 1, 3, 2, 1, 3, 3, 3, 2],
  [0, 0, 0, 1, 0, 0, 1, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 1, 0, 0, 1, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 2, 1],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 2, 1],
  [0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 1, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 1, 3],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3, 3],
  [0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 1, 3, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 3, 2, 1, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 3, 3],
  [0, 0, 0, 0, 1, 0, 1, 3, 3, 3, 2, 1, 3, 2],
  [0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 3, 2],
  [0, 0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 3, 2, 3],
  [0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3, 3],
  [0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 3]
]

private def hintTable : List (List Nat × List LoweringHint) := [
  ([0, 0, 0, 1, 3, 3, 2, 1, 0, 0, 1, 3, 2, 3], [⟨5,0,0,4,9⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 3, 2, 1, 0, 0, 1, 3, 2, 3, 3], [⟨4,0,0,4,10⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 1, 1, 0, 0, 3, 3, 2, 1, 3, 2, 3], [⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 1, 0, 0, 3, 2, 1, 3, 2, 3, 3], [⟨5,2,2,3,9⟩, ⟨6,1,1,2,8⟩, ⟨7,0,0,1,7⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 3, 3, 3, 2, 1, 0, 1, 3, 2], [⟨7,0,0,3,7⟩, ⟨9,0,0,0,2⟩, ⟨12,0,0,5,3⟩]),
  ([0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 3, 2], [⟨5,0,0,3,9⟩, ⟨7,0,0,0,2⟩, ⟨12,0,0,5,3⟩]),
  ([0, 0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 2, 3], [⟨6,0,0,3,8⟩, ⟨8,0,0,0,2⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 3, 3, 2, 3], [⟨6,0,0,0,2⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 3, 3], [⟨5,0,0,3,9⟩, ⟨7,0,0,0,2⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 3, 3, 3], [⟨6,0,0,0,2⟩, ⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 1, 1, 0, 3, 3, 3, 2, 1, 3, 2], [⟨9,0,0,1,5⟩, ⟨12,0,0,7,3⟩]),
  ([0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 3, 3, 2], [⟨6,1,1,2,8⟩, ⟨7,0,0,1,7⟩, ⟨12,0,0,7,3⟩]),
  ([0, 0, 0, 0, 1, 1, 0, 3, 3, 2, 1, 3, 2, 3], [⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 1, 0, 3, 2, 1, 3, 2, 3, 3], [⟨6,1,1,2,8⟩, ⟨7,0,0,1,7⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 1, 0, 2, 1, 3, 2, 3, 3, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 3, 3, 2, 1, 3, 2, 1], [⟨8,0,0,1,6⟩, ⟨11,0,0,7,4⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 3, 3, 2, 1], [⟨4,2,2,3,10⟩, ⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨11,0,0,7,4⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 3, 2, 1, 3], [⟨7,0,0,1,7⟩, ⟨10,0,0,1,4⟩]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 3, 3, 3, 2, 1, 3], [⟨10,0,0,1,4⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 2, 1, 3, 2, 1, 3, 3], [⟨4,2,2,3,10⟩, ⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨9,0,0,1,5⟩]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 3, 2, 1, 3, 3, 3], [⟨8,0,0,1,6⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 3, 3, 2, 1, 1, 3, 2], [⟨8,0,0,2,6⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 3, 3, 3, 2], [⟨4,2,2,4,10⟩, ⟨5,1,1,3,9⟩, ⟨6,0,0,2,8⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 3, 2, 1, 1, 3, 2, 3], [⟨7,0,0,2,7⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 1, 3, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 0, 3, 2, 1, 1, 3, 2, 3, 3], [⟨4,2,2,4,10⟩, ⟨5,1,1,3,9⟩, ⟨6,0,0,2,8⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 1, 0, 0, 2, 1, 1, 3, 2, 3, 3, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 1, 0, 0, 1, 3, 3, 3, 2, 1, 3, 2], [⟨9,0,0,1,5⟩, ⟨12,0,0,7,3⟩]),
  ([0, 0, 0, 1, 0, 0, 1, 3, 2, 1, 3, 3, 3, 2], [⟨7,0,0,1,7⟩, ⟨12,0,0,7,3⟩]),
  ([0, 0, 0, 1, 0, 0, 1, 3, 3, 2, 1, 3, 2, 3], [⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 1, 0, 0, 1, 3, 2, 1, 3, 2, 3, 3], [⟨7,0,0,1,7⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 1, 0, 0, 1, 2, 1, 3, 2, 3, 3, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 2, 1], [⟨8,0,0,1,6⟩, ⟨11,0,0,7,4⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 2, 1], [⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨11,0,0,7,4⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 1, 3], [⟨7,0,0,1,7⟩, ⟨10,0,0,1,4⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 1, 3], [⟨10,0,0,1,4⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 3, 3], [⟨5,1,1,2,9⟩, ⟨6,0,0,1,8⟩, ⟨9,0,0,1,5⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3, 3], [⟨8,0,0,1,6⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 1, 3, 2], [⟨8,0,0,2,6⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 1, 3, 3, 3, 2], [⟨5,1,1,3,9⟩, ⟨6,0,0,2,8⟩, ⟨12,0,0,6,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 1, 3, 2, 3], [⟨7,0,0,2,7⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 1, 3, 3, 3, 2, 3], [⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 1, 3, 2, 3, 3], [⟨5,1,1,3,9⟩, ⟨6,0,0,2,8⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 1, 3, 2, 3, 3, 3], [⟨9,0,0,0,5⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 3, 3, 2, 1, 3, 2], [⟨4,0,0,0,8⟩, ⟨9,0,0,1,5⟩, ⟨12,0,0,7,3⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 3, 2], [⟨4,0,0,0,6⟩, ⟨7,0,0,1,7⟩, ⟨12,0,0,7,3⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 2, 3], [⟨4,0,0,0,7⟩, ⟨8,0,0,1,6⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 3, 2, 3], [⟨4,0,0,0,5⟩, ⟨11,0,0,0,3⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3, 3], [⟨4,0,0,0,6⟩, ⟨7,0,0,1,7⟩, ⟨10,0,0,0,4⟩]),
  ([0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 3], [⟨4,0,0,0,5⟩, ⟨9,0,0,0,5⟩])
]

def hints := checkedFiveHints hintTable

theorem hints_checked (r : List Nat) :
    (hints r).all (checkLoweringHint (decodeIndices 4 r)) = true := checkedFiveHints_checked _ r

private def p (i : Fin 4) : Crossing 4 := ⟨i,.positive⟩
private def m (i : Fin 4) : Crossing 4 := ⟨i,.negative⟩

private def paths : ShorteningTable 4 := [
  ([p 0, p 0, p 0, p 0, p 1, m 3, m 3, m 3, p 2, m 1, p 0, m 1, m 3, p 2],
   [.flype 5 3 7 false, .fixed 4 [.cycle 9, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 3, p 2, m 1, p 0, m 1, m 3, m 3, m 3, p 2],
   [.fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 3, m 3, p 2, m 1, p 0, m 1, m 3, p 2, m 3],
   [.fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 10, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, p 2, m 1, p 0, m 1, m 3, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 1], .fixed 4 [.cycle 2, .braid 0 0 0], .flype 3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, m 3, p 2, m 1, p 0, m 1, m 3, p 2, m 3, m 3],
   [.fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 10, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, p 1, p 2, m 1, p 0, m 1, m 3, p 2, m 3, m 3, m 3],
   [.fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 10, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 1], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, m 3, p 2, p 1, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 11, .braid 0 1 1], .fixed 4 [.cycle 2, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, m 3, m 3, p 2, p 1, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 12, .braid 0 1 1], .fixed 4 [.cycle 2, .braid 1 5 6], .fixed 4 [.cycle 1, .braid 0 0 6], .fixed 4 [.cycle 1, .braid 0 0 6], .trim 1 false]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, m 3, m 3, p 2, m 1, m 3],
   [.flype 8 3 5 false, .flype 6 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 4], .fixed 4 [.cycle 2, .braid 0 0 3], .flype 3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 3, m 3, m 3, p 2, m 1, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, m 3, m 3, p 2, m 1, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 12, .cancel 0 1]]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 3, p 2, p 1, m 3, p 2, m 1, m 3, m 3],
   [.fixed 4 [.cycle 0, .exposeCycle 6], .flype 0 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 4], .fixed 4 [.cycle 2, .braid 0 0 3], .flype 3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, p 1, m 3, m 3, m 3],
   [.fixed 4 [.cycle 3, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 9, .braid 0 3 3], .fixed 4 [.cycle 2, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 2, m 1, m 3, p 2, p 1, m 3, m 3, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 11, .cancel 0 2]]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, p 2, p 1, m 3, p 2, m 1, m 3, m 3, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 0, .exposeCycle 5], .fixed 4 [.cycle 4, .braid 0 0 0], .fixed 4 [.cycle 8, .braid 0 0 4], .fixed 4 [.cycle 6, .braid 0 0 4], .fixed 4 [.cycle 2, .braid 0 0 3], .flype 3 4 5 false, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 13, .cancel 0 0]]),
  ([p 0, p 0, p 0, p 0, p 1, p 0, m 2, p 1, m 3, p 2, m 1, m 3, m 3, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 0, m 1, m 0, m 2, p 1, m 3, p 2, m 1, m 3, m 3, m 3],
   [.flype 0 4 5 true, .fixed 4 [.cycle 0, .braid 0 0 0], .fixed 4 [.cycle 10, .cancel 0 3]]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 1, m 3, m 3, m 3, p 2, p 1, m 3, p 2],
   [.flype 7 3 5 false, .fixed 4 [.cycle 7, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 0], .flype 8 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 1, m 3, p 2, p 1, m 3, m 3, m 3, p 2],
   [.fixed 4 [.cycle 0, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 0], .flype 8 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 1, m 3, m 3, p 2, p 1, m 3, p 2, m 3],
   [.fixed 4 [.cycle 0, .exposeCycle 7], .fixed 4 [.cycle 0, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 0], .flype 8 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, m 3, m 3, p 2, m 3],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .flype 8 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 1, m 3, p 2, p 1, m 3, p 2, m 3, m 3],
   [.fixed 4 [.cycle 0, .exposeCycle 7], .fixed 4 [.cycle 6, .braid 0 0 0], .flype 8 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true]),
  ([p 0, p 0, p 0, p 0, m 1, p 0, m 1, p 2, p 1, m 3, p 2, m 3, m 3, m 3],
   [.fixed 4 [.cycle 6, .braid 0 0 0], .flype 8 4 5 true, .fixed 4 [.cycle 2, .exposeCycle 4], .fixed 4 [.cycle 3, .braid 0 0 6], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .fixed 4 [.cycle 13, .braid 0 0 0], .trim 1 true])
]

set_option maxHeartbeats 6000000 in
theorem checkedPaths : checkReplayTableFor shorteningTarget paths = true := by decide +kernel

private def replayCodes : List (List Nat × List Nat) := [
  ([0, 0, 0, 0, 1, 3, 3, 3, 2, 1, 0, 1, 3, 2], [15099584380066]),
  ([0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 3, 3, 2], [15249323196226]),
  ([0, 0, 0, 0, 1, 3, 3, 2, 1, 0, 1, 3, 2, 3], [22012658190154]),
  ([0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 3, 3, 2, 3], [22029295836394]),
  ([0, 0, 0, 0, 1, 3, 2, 1, 0, 1, 3, 2, 3, 3], [22780777502386]),
  ([0, 0, 0, 0, 1, 2, 1, 0, 1, 3, 2, 3, 3, 3], [22866124092634]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 3, 2, 1, 3, 2, 1], [11843443903402]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 3, 3, 2, 1], [11861810504362]),
  ([0, 0, 0, 0, 1, 0, 3, 3, 2, 1, 3, 2, 1, 3], [21650864442274]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 3, 3, 2, 1, 3], [21370476229723, 21370480953643, 21652905175714, 21652905700594, 21652905766204]),
  ([0, 0, 0, 0, 1, 0, 3, 2, 1, 3, 2, 1, 3, 3], [22740577835482]),
  ([0, 0, 0, 0, 1, 0, 2, 1, 3, 2, 1, 3, 3, 3], [22858170907483, 22858175631403, 22861657101394, 22861657626274, 22861657691884]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 3, 3, 2, 1, 3, 2], [15083826747634]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 3, 3, 2], [15249126156274]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 3, 2, 1, 3, 2, 3], [22010905090954]),
  ([0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 3, 3, 2, 3], [22029271691914]),
  ([0, 0, 0, 0, 1, 0, 1, 3, 2, 1, 3, 2, 3, 3], [22780580462434]),
  ([0, 0, 0, 0, 1, 0, 1, 2, 1, 3, 2, 3, 3, 3], [22866099948154])
]

theorem checkedCodes : FiveBandCases.checkCodes paths replayCodes = true := by decide +kernel

def rejects := FiveBandCases.checkOrder hints replayCodes

def batchOrders (offset : Nat) : List (List Nat) := (orders.drop offset).take 5

def offsets : List Nat := [0,5,10,15,20,25,30,35,40,45,50]

theorem batches_eq : offsets.flatMap batchOrders = orders := by decide +kernel

end Jones.FourteenCrossing.Five5324
