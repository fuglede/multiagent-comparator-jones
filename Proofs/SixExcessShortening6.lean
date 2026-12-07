import Proofs.SixExcessShortening

/-! Checked shortening recipes at six excess crossings on 6 strands. -/

namespace Jones.OverlapPartition.SixExcess6

open BoundaryMatchingTransfer BraidReduction AdjacentProjection

def exceptions : List (BraidWord 5) := [
  [⟨0,.positive⟩,⟨0,.positive⟩,⟨1,.negative⟩,⟨0,.positive⟩,⟨2,.negative⟩,⟨1,.negative⟩,⟨3,.positive⟩,⟨2,.positive⟩,⟨4,.negative⟩,⟨3,.positive⟩,⟨4,.negative⟩],
  [⟨0,.positive⟩,⟨0,.positive⟩,⟨1,.negative⟩,⟨0,.positive⟩,⟨2,.positive⟩,⟨1,.negative⟩,⟨3,.positive⟩,⟨2,.negative⟩,⟨4,.negative⟩,⟨3,.positive⟩,⟨4,.negative⟩],
  [⟨0,.positive⟩,⟨1,.negative⟩,⟨0,.positive⟩,⟨2,.negative⟩,⟨1,.negative⟩,⟨3,.positive⟩,⟨2,.positive⟩,⟨4,.negative⟩,⟨3,.positive⟩,⟨4,.negative⟩,⟨4,.negative⟩],
  [⟨0,.positive⟩,⟨1,.negative⟩,⟨0,.positive⟩,⟨2,.positive⟩,⟨1,.negative⟩,⟨3,.positive⟩,⟨2,.negative⟩,⟨4,.negative⟩,⟨3,.positive⟩,⟨4,.negative⟩,⟨4,.negative⟩]
]

private def recipes : Array (List (Edit 5)) := #[
  [.cycle 1, .braid 0 0 0, .cycle 7, .braid 3 3 3],
  [.cycle 3, .exposeCycle 1, .braid 0 0 5, .cycle 1, .braid 0 0 5],
  [.cycle 3, .braid 0 0 0, .cycle 7, .exposeCycle 1, .exposeCycle 1, .exposeCycle 2, .braid 1 1 6],
  [.braid 0 0 0],
  [.cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 5, .cycle 1, .braid 0 0 5],
  [.cycle 4, .exposeCycle 1, .braid 0 0 0, .cycle 8, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 4],
  [.cycle 7, .braid 0 3 3, .cycle 6, .exposeCycle 1, .braid 0 0 2, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 2, .braid 0 1 1],
  [.cycle 3, .braid 0 0 0, .cycle 7, .exposeCycle 1, .braid 1 1 1, .cycle 2, .exposeCycle 2, .braid 0 1 5, .cycle 1, .braid 0 0 5],
  [.cycle 5, .braid 0 0 0, .cycle 2, .braid 0 0 0, .cycle 3, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 1 2, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 2, .braid 0 1 1],
  [.cycle 9, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 8, .braid 0 0 1, .cycle 5, .exposeCycle 1, .exposeCycle 1, .braid 0 3 3],
  [.cycle 6, .exposeCycle 1, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .exposeCycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 5],
  [.cycle 8, .braid 0 0 0],
  [.cycle 5, .braid 0 0 0, .cycle 5, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
  [.cycle 7, .braid 0 0 0, .cycle 3, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 1 2, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 2, .braid 0 1 1],
  [.cycle 7, .braid 0 0 0],
  [.cycle 8, .braid 0 0 0, .cycle 2, .exposeCycle 1, .exposeCycle 1, .exposeCycle 2, .braid 0 2 3, .cycle 1, .braid 0 0 3],
  [.cycle 10, .exposeCycle 1, .exposeCycle 1, .braid 0 1 2, .cycle 8, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 4],
  [.cycle 7, .braid 0 0 0, .cycle 1, .braid 0 0 0],
  [.cycle 10, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 1 2, .cycle 6, .exposeCycle 1, .exposeCycle 1, .exposeCycle 2, .braid 0 1 1]
]

private def entries : List (List Nat × List (Option Nat)) := [
  ([0, 0, 1, 0, 2, 1, 3, 2, 4, 3, 4], [some 0, some 1, some 0, some 1, some 1, some 0, none, none]),
  ([0, 1, 0, 1, 2, 1, 3, 2, 4, 3, 4], [some 2, some 3, some 4, some 3, some 4, some 3]),
  ([0, 1, 0, 2, 1, 3, 2, 1, 4, 3, 4], [some 5, some 6, some 3, some 5, some 3, some 3]),
  ([0, 1, 0, 2, 1, 2, 3, 2, 4, 3, 4], [some 7, some 8]),
  ([0, 1, 0, 2, 1, 3, 2, 4, 3, 2, 4], [some 9, some 10]),
  ([0, 1, 0, 3, 2, 1, 4, 3, 2, 2, 4], []),
  ([0, 1, 0, 2, 1, 3, 2, 3, 4, 3, 4], [some 11, some 11, some 11, some 12, some 13, some 12]),
  ([0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 3], [some 14, some 15, some 15, some 14, some 14, some 16]),
  ([0, 1, 0, 2, 1, 3, 2, 4, 3, 4, 4], [some 17, some 18, some 18, some 18, some 17, some 17, none, none])
]

private theorem entries_cover : entries.map Prod.fst = sixExcessUnsignedOrders 5 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem checked_entry (entry : List Nat × List (Option Nat)) (known : entry ∈ entries) :
    checkShorteningBatch recipes exceptions (sixExcessBatch Strands6.model entry.1) entry.2 = true := by
  simp only [entries, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every signing that passes the test either has a checked shortening
or is one of the recorded exceptions. -/
theorem shorten_of_passes (w : BraidWord 5) (signedMember : w ∈ sixExcessSignedWords 5)
    (passes : unitAtTwo Strands6.model w = true) (knot : IsKnot ⟨5,w⟩)
    (unit : jonesCoefficient ⟨5,w⟩ = oneCoefficient) :
    w ∈ exceptions ∨ IsUnknot ⟨5,w⟩ ∨ ∃ small : Braid, MarkovEquivalent ⟨5,w⟩ small ∧
      small.gaps < 5 ∧ small.word.length ≤ small.gaps+6 := by
  have order := (mem_sixExcessSignedWords_iff w).mp signedMember |>.1
  rw [← entries_cover] at order
  obtain ⟨⟨is,refs⟩,known,same⟩ := List.mem_map.mp order
  change is = unsigned w at same
  subst is
  exact checkShorteningBatch_sound recipes exceptions _ refs (checked_entry _ known) w
    (mem_sixExcessBatch Strands6.model w signedMember passes) knot unit

end Jones.OverlapPartition.SixExcess6
