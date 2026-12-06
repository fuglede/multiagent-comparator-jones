import Proofs.FourteenCrossingFiveBandCases

/-! Check replay indexes by looking up the claimed position of each code. -/

namespace Jones.FourteenCrossing.FiveBandCases

open ThirteenCrossing

/-- The codes of checked Artin and band replay sources. -/
def availableReplayCodes (replays : ShorteningTable 4) : List Nat :=
  (replays.map fun entry => replayWordCode entry.1) ++ words.map replayWordCode

/-- Check the claimed position of every code in a batch. -/
def checkReplayCodeIndices (available keys positions : List Nat) : Bool :=
  let table := available.toArray
  (positions.map fun i => table[i]?) == keys.map some

theorem codes_mem_of_indices (available keys positions : List Nat)
    (checked : checkReplayCodeIndices available keys positions = true) :
    ∀ key ∈ keys, key ∈ available := by
  intro key member
  have equal := beq_iff_eq.mp checked
  have mapped : some key ∈ positions.map (fun i => available.toArray[i]?) :=
    equal ▸ List.mem_map_of_mem member
  obtain ⟨index, _, found⟩ := List.mem_map.mp mapped
  exact List.mem_of_getElem? (by simpa using found)

theorem checkCodes_of_indices (replays : ShorteningTable 4) (entries : List (List Nat × List Nat))
    (positions : List Nat)
    (checked : checkReplayCodeIndices (availableReplayCodes replays)
      (entries.map Prod.snd).flatten positions = true) : checkCodes replays entries = true := by
  apply List.all_eq_true.mpr
  intro key member
  exact List.contains_iff_mem.mpr (codes_mem_of_indices _ _ _ checked key member)

end Jones.FourteenCrossing.FiveBandCases
