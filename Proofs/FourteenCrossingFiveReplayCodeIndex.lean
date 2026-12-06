import Proofs.FourteenCrossingFiveBandCases

/-! Check replay-code membership using indices into the checked replay tables. -/
namespace Jones.FourteenCrossing.FiveBandCases

open ThirteenCrossing

/-- The listed positions must be valid and reproduce the indexed codes in order. -/
def checkCodeIndices (replays : ShorteningTable 4) (entries : List (List Nat × List Nat))
    (indices : List Nat) : Bool :=
  let codes := ((replays.map fun entry => replayWordCode entry.1) ++ words.map replayWordCode).toArray
  indices.all (fun index => decide (index < codes.size)) &&
    ((entries.map Prod.snd).flatten == indices.map (fun index => codes[index]?.getD 0))

/-- A verified position list proves replay-code membership for the whole block. -/
theorem checkCodes_of_code_indices {replays : ShorteningTable 4} {entries : List (List Nat × List Nat)}
    {indices : List Nat} (checked : checkCodeIndices replays entries indices = true) :
    checkCodes replays entries = true := by
  let codes := (replays.map fun entry => replayWordCode entry.1) ++ words.map replayWordCode
  change (indices.all (fun index => decide (index < codes.toArray.size)) &&
    ((entries.map Prod.snd).flatten == indices.map (fun index => codes.toArray[index]?.getD 0))) = true at checked
  obtain ⟨bounds, same⟩ := Bool.and_eq_true_iff.mp checked
  apply List.all_eq_true.mpr
  intro code listed
  rw [beq_iff_eq.mp same] at listed
  obtain ⟨index, inList, rfl⟩ := List.mem_map.mp listed
  have bound : index < codes.length := by simpa using List.all_eq_true.mp bounds index inList
  apply List.contains_iff_mem.mpr
  change codes.toArray[index]?.getD 0 ∈ codes
  simp [List.getElem?_eq_getElem bound]

end Jones.FourteenCrossing.FiveBandCases
