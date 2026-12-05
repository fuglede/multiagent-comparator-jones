import Proofs.FourStrandElevenOrbits
import Proofs.BraidMarkovReplay

/-! Explicit Markov sequences to the unknot for twenty-one orbit representatives. -/

namespace Jones.FourStrandEleven

open FourStrandNine (Word)

private def certificates : List (Nat × List BraidMarkovReplay.Edit) := [
  (0, [.fixed 3 [.cycle 6, .exposeCycle 1],
    .stabilize 3 false .positive,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 10, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 9, .braid 0 0 1, .cycle 2, .braid 1 1 3, .cycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3, .cycle 1, .braid 0 0 3],
    .trim 1 true,
    .fixed 3 [.cycle 10, .cancel 0 0],
    .fixed 3 [.cycle 4, .braid 0 0 3, .cycle 5, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 5 false,
    .fixed 2 [.cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (2, [.stabilize 3 true .positive,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 11, .braid 0 0 0],
    .trim 1 true,
    .fixed 3 [.cycle 2, .braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 2, .exposeCycle 4, .cycle 3, .braid 0 0 3, .cycle 5, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0],
    .trim 1 false,
    .fixed 2 [.cycle 9, .cancel 0 0, .cycle 7, .cancel 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (3, [.stabilize 3 true .positive,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 11, .braid 0 0 0, .cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 6, .cycle 11, .braid 0 0 0],
    .trim 1 true,
    .stabilize 4 false .negative,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 5, .exposeCycle 7, .cycle 6, .braid 0 0 1, .cycle 3, .braid 0 0 0],
    .trim 1 false,
    .fixed 3 [.cycle 1, .braid 0 0 0, .cycle 2, .exposeCycle 4, .cycle 3, .braid 0 0 3, .cycle 5, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0],
    .trim 1 false,
    .fixed 2 [.cycle 9, .cancel 0 0, .cycle 7, .cancel 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (16, [.stabilize 2 true .positive,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 8, .exposeCycle 4, .cycle 3, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 2, .exposeCycle 2, .cycle 1, .exposeCycle 1, .braid 0 0 0],
    .trim 1 true,
    .stabilize 5 true .negative,
    .fixed 4 [.cycle 9, .braid 1 1 1, .cycle 2, .braid 1 1 1],
    .trim 1 false,
    .fixed 3 [.cycle 8, .braid 0 0 2],
    .fixed 3 [.cycle 3, .cancel 0 0, .cycle 8, .cancel 0 0],
    .trim 6 true,
    .fixed 2 [.cycle 4, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (17, [.stabilize 10 false .positive,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 9, .exposeCycle 3, .cycle 2, .braid 0 0 1, .cycle 11, .exposeCycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 2],
    .trim 1 true,
    .fixed 3 [.cycle 10, .cancel 0 0],
    .fixed 3 [.cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 5, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 3 false,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (18, [.stabilize 2 true .positive,
    .fixed 4 [.cycle 10, .braid 0 0 0, .cycle 9, .exposeCycle 3, .cycle 2, .braid 0 0 1, .cycle 1, .braid 0 0 1, .cycle 2, .exposeCycle 2, .cycle 1, .exposeCycle 1, .exposeCycle 1, .braid 0 0 0],
    .trim 1 true,
    .stabilize 4 true .negative,
    .fixed 4 [.cycle 9, .braid 1 1 1, .cycle 2, .braid 1 1 1],
    .trim 1 false,
    .fixed 3 [.cycle 8, .braid 0 0 2],
    .fixed 3 [.cycle 3, .cancel 0 0, .cycle 8, .cancel 0 0],
    .trim 6 true,
    .fixed 2 [.cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (6, [.exchange 6 10 false,
    .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 9, .cancel 0 1, .braid 0 0 1, .cycle 8, .cancel 0 0, .braid 0 0 1, .cycle 1, .braid 0 0 1],
    .trim 1 true,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (9, [.exchange 6 10 false,
    .fixed 3 [.cycle 5, .braid 0 0 0, .cycle 4, .braid 0 0 0, .cycle 9, .cancel 0 1, .braid 0 0 1, .cycle 8, .cancel 0 0, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 1],
    .trim 3 false,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (14, [.exchange 6 10 false,
    .fixed 3 [.cycle 9, .braid 0 0 0, .cycle 8, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 5, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .stabilize 3 true .negative,
    .fixed 4 [.cycle 6, .braid 0 0 1, .cycle 2, .braid 1 1 2],
    .trim 1 false,
    .fixed 3 [.cycle 1, .braid 0 0 1],
    .trim 1 true,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (24, [.fixed 3 [.cycle 1, .braid 0 0 0, .cycle 5, .braid 0 0 0],
    .exchange 3 9 false,
    .fixed 3 [.cycle 2, .braid 0 0 0, .cycle 6, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1, .cycle 1, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 1, .exposeCycle 1, .braid 0 0 0],
    .trim 1 true,
    .fixed 2 [.cycle 5, .cancel 0 0, .cycle 3, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (1, [.flype 1 3 4 true,
    .fixed 3 [.braid 0 0 0, .cycle 10, .cancel 0 0, .cycle 6, .braid 0 0 0],
    .flype 8 2 3 false,
    .fixed 3 [.braid 0 0 0, .cycle 8, .cancel 0 0, .cycle 5, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 3 false,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (4, [.flype 1 3 4 true,
    .fixed 3 [.braid 0 0 0, .cycle 10, .cancel 0 0],
    .flype 2 2 7 true,
    .stabilize 7 true .negative,
    .fixed 4 [.cycle 6, .braid 2 2 2, .cycle 4, .braid 0 0 1, .cycle 6, .braid 0 0 0],
    .trim 1 true,
    .fixed 3 [.cycle 1, .braid 0 0 0],
    .trim 1 false,
    .fixed 2 [.cycle 7, .cancel 0 0, .braid 0 0 0, .cycle 5, .cancel 0 0, .braid 0 0 0, .cycle 3, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (5, [.flype 9 2 8 false,
    .fixed 3 [.cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .flype 1 3 4 true,
    .fixed 3 [.cycle 2, .exposeCycle 3, .cycle 2, .braid 0 0 2, .cycle 4, .braid 0 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 5 false,
    .fixed 2 [.cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (7, [.fixed 3 [.cycle 4, .braid 0 0 0],
    .flype 8 2 4 true,
    .fixed 3 [.cycle 10, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 6, .exposeCycle 1, .exposeCycle 1, .braid 0 0 1],
    .trim 1 true,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (8, [.fixed 3 [.cycle 6, .braid 0 0 0],
    .flype 2 2 9 false,
    .fixed 3 [.cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5, .braid 0 0 0],
    .flype 2 2 7 false,
    .fixed 3 [.cycle 7, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .flype 0 2 3 true,
    .fixed 3 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 2, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 3 false,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (10, [.flype 1 2 3 true,
    .fixed 3 [.braid 0 0 0, .cycle 10, .cancel 0 0],
    .flype 4 2 4 false,
    .fixed 3 [.cycle 8, .braid 0 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0, .exposeCycle 1, .braid 0 0 1, .cycle 1, .braid 0 0 1],
    .trim 1 false,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (11, [.flype 1 2 3 true,
    .fixed 3 [.braid 0 0 0, .cycle 10, .cancel 0 0, .cycle 7, .exposeCycle 2, .cycle 1, .braid 0 0 1, .cycle 8, .braid 0 0 0],
    .trim 1 false,
    .fixed 2 [.cycle 7, .cancel 0 0, .braid 0 0 0, .cycle 5, .cancel 0 0, .cycle 3, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (12, [.flype 9 2 7 false,
    .fixed 3 [.cycle 10, .braid 0 0 0, .cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .flype 2 2 3 true,
    .fixed 3 [.cycle 2, .exposeCycle 2, .cycle 1, .braid 0 0 3, .cycle 8, .braid 0 0 0],
    .trim 1 true,
    .fixed 2 [.cycle 4, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (13, [.flype 1 2 3 true,
    .fixed 3 [.braid 0 0 0, .cycle 10, .cancel 0 0, .cycle 8, .exposeCycle 1, .braid 0 0 1],
    .exchange 1 6 false,
    .fixed 3 [.braid 0 0 0, .cycle 5, .braid 0 0 0, .cycle 2, .cancel 0 1, .braid 0 0 1, .cycle 6, .cancel 0 0],
    .trim 0 true,
    .fixed 2 [.braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 0 false,
    .trim 0 false]),
  (15, [.flype 9 2 8 false,
    .fixed 3 [.cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 5, .exposeCycle 1, .braid 0 0 2, .cycle 1, .braid 0 0 2],
    .trim 1 true,
    .fixed 2 [.cycle 7, .cancel 0 0, .cycle 3, .braid 0 0 0, .cycle 2, .cancel 0 0, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 1 false,
    .trim 0 false]),
  (19, [.fixed 3 [.insert 2 .positive, .cycle 1, .braid 0 0 2, .cycle 10, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .flype 10 2 8 false,
    .fixed 3 [.cycle 10, .braid 0 0 0, .cycle 9, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .flype 1 2 4 true,
    .fixed 3 [.cycle 3, .exposeCycle 2, .cycle 1, .braid 0 0 2, .cycle 8, .braid 0 0 0],
    .trim 1 true,
    .fixed 2 [.cycle 7, .cancel 0 0, .cycle 4, .braid 0 0 0, .cycle 2, .cancel 0 0, .cycle 1, .braid 0 0 0, .cycle 2, .cancel 0 0],
    .trim 0 false,
    .trim 0 false])
]

private def verifiedUnknot (entry : Nat × List BraidMarkovReplay.Edit) : Bool :=
  orbitRepresentatives[entry.1]?.any fun word =>
    BraidMarkovReplay.checkUnknot ⟨3,word⟩ entry.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem certificates_verified : certificates.all verifiedUnknot = true := by
  decide +kernel

/-- Orbit representatives with a checked replay reaching the one-strand unknot. -/
def certifiedRepresentatives : List Word :=
  certificates.filterMap fun entry => orbitRepresentatives[entry.1]?

theorem certifiedRepresentatives_length : certifiedRepresentatives.length = 21 := by
  decide +kernel

theorem certifiedRepresentative_isUnknot (w : Word) (listed : w ∈ certifiedRepresentatives) :
    IsUnknot ⟨3,w⟩ := by
  obtain ⟨⟨index,edits⟩,member,equal⟩ := List.mem_filterMap.mp listed
  change orbitRepresentatives[index]? = some w at equal
  have good := List.all_eq_true.mp certificates_verified _ member
  exact BraidMarkovReplay.checkUnknot_sound (by simpa [verifiedUnknot,equal] using good)

private def exchangeSource : Word := orbitRepresentatives[23]!
private def exchangeTarget : Word := orbitRepresentatives[22]!

private theorem exchange_remaining : MarkovEquivalent ⟨3,exchangeSource⟩ ⟨3,exchangeTarget⟩ := by
  let replay := BraidExchange.exchangeAt exchangeSource 4 9
  have reached : replay.map (·.val) = some exchangeTarget := by decide +kernel
  cases h : replay with
  | none => simp [h] at reached
  | some result =>
    have same : result.val = exchangeTarget := by simpa [h] using reached
    exact same ▸ result.property

def remainingRepresentatives : List Word :=
  orbitRepresentatives.filter fun w => !certifiedRepresentatives.contains w && w != exchangeSource

theorem remainingRepresentatives_length : remainingRepresentatives.length = 3 := by
  decide +kernel

private theorem exchangeTarget_remaining : exchangeTarget ∈ remainingRepresentatives := by
  decide +kernel

/-- Use a certified replay, or identify the corresponding outstanding leader. -/
theorem orbitRepresentative_detected (v : Word) (listed : v ∈ orbitRepresentatives) :
    IsUnknot ⟨3,v⟩ ∨ ∃ w ∈ remainingRepresentatives, IsUnknot ⟨3,v⟩ ↔ IsUnknot ⟨3,w⟩ := by
  by_cases solved : v ∈ certifiedRepresentatives
  · exact .inl (certifiedRepresentative_isUnknot v solved)
  · by_cases exchange : v = exchangeSource
    · subst v
      exact .inr ⟨exchangeTarget,exchangeTarget_remaining,
        ⟨exchange_remaining.symm.trans,exchange_remaining.trans⟩⟩
    · exact .inr ⟨v,List.mem_filter.mpr ⟨listed,by simp [solved,exchange]⟩,Iff.rfl⟩

/-- Remove the orbit representatives with a checked Markov sequence to the unknot. -/
theorem reduce_eleven_crossings_to_remaining (b : Braid) (length : b.word.length ≤ 11)
    (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient) :
    IsUnknot b ∨
      (∃ v ∈ remainingRepresentatives, IsUnknot b ↔ IsUnknot ⟨3,v⟩) ∨
      ∃ v ∈ unresolvedAfterOrbits, IsKnot ⟨3,v⟩ ∧
        jonesCoefficient ⟨3,v⟩ = oneCoefficient ∧ (IsUnknot b ↔ IsUnknot ⟨3,v⟩) := by
  rcases reduce_eleven_crossings_to_orbits b length knot unit with done | rep | outside
  · exact .inl done
  · obtain ⟨v,listed,equiv⟩ := rep
    rcases orbitRepresentative_detected v listed with solved | ⟨w,remaining,transfer⟩
    · exact .inl (equiv.mpr solved)
    · exact .inr (.inl ⟨w,remaining,equiv.trans transfer⟩)
  · exact .inr (.inr outside)

end Jones.FourStrandEleven
