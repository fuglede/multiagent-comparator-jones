import Proofs.FourteenCrossingProfiles.Seven322223ThirdInputs

/-! Indexed Markov replays for the signings that pass the batched exact evaluation. -/

namespace Jones.FourteenCrossing.Seven322223.Third

private def recipes : Array (List BraidMarkovReplay.Edit) := #[
  [.fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 8, .braid 5 5 5]],
  [.fixed 6 [.cycle 13, .braid 0 6 8], .fixed 6 [.cycle 13, .braid 0 0 0]],
  [.fixed 6 [.cycle 8, .braid 1 1 2], .fixed 6 [.cycle 1, .braid 0 0 2]],
  [.flype 0 2 3 true, .fixed 6 [.cycle 2, .exposeCycle 2], .fixed 6 [.cycle 1, .braid 0 0 8], .fixed 6 [.cycle 13, .braid 0 0 0]],
  [.fixed 6 [.cycle 1, .braid 0 0 0], .fixed 6 [.cycle 2, .braid 0 0 0], .fixed 6 [.cycle 13, .exposeCycle 1], .fixed 6 [.cycle 0, .braid 0 0 9]]
]

private def keys : Array (List Nat) := #[
  [],
  [],
  [0, 0, 0, 0],
  [0, 0, 1, 0, 0, 1, 0],
  [],
  [],
  [2, 0, 0, 2, 0, 0, 0, 2, 0, 0, 2, 0],
  [2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0],
  [0, 0],
  [2, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 3, 0, 1],
  [0, 0, 1, 0, 0, 1, 0, 0, 3, 4, 0, 0, 1, 1, 0],
  [0, 0],
  [1, 0, 0, 1, 0],
  [0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0],
  [2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 0, 0, 0],
  [2, 0, 0, 2, 0, 2, 2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0],
  [2, 0, 2, 2, 0, 0, 0, 2, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0],
  [1, 0, 1, 1, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 3, 0, 0, 1, 1, 0],
  [1, 1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0],
  [1, 1, 0, 0, 0, 0, 0],
  [2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 2, 2, 0],
  [2, 0, 0, 0, 2, 0, 0, 2, 2, 0, 2, 0],
  [2, 0, 0, 2, 0, 2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 2],
  [2, 0, 2, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 2, 2, 0, 0, 0, 0, 0, 2, 2, 0],
  [0, 0, 1, 1],
  [0, 0, 3, 0, 0, 1, 1, 0, 1],
  [1, 0, 1, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 3],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 3, 4, 0],
  [0, 0, 2, 0, 0, 2, 2, 0, 2, 0],
  [0, 0, 2, 2, 0, 2, 0, 2, 0]
]

def check (i : Nat) : Bool :=
  match suffixes[i]? with
  | none => false
  | some suffix => checkIndexedShortenings recipes (batch suffix) (keys[i]?.getD [])

theorem detected (i : Nat) (suffix : BraidWord 6) (entry : suffixes[i]? = some suffix)
    (checked : check i = true) (w : BraidWord 6) (member : w ∈ batch suffix)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  unfold check at checked
  rw [entry] at checked
  exact checkIndexedShortenings_sound recipes (batch suffix) _ checked w member knot unit

end Jones.FourteenCrossing.Seven322223.Third
