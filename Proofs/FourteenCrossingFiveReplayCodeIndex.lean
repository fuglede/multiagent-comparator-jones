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

/-- Consume codes in table order. Each offset counts from the previous
position, with zero reusing that position. -/
def checkReplayCodeOffsets (codes : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (offset, expected) :: tail =>
    match codes.drop offset with
    | [] => false
    | code :: rest => (code == expected) && checkReplayCodeOffsets (code :: rest) tail

private theorem mem_of_checkReplayCodeOffsets {codes : List Nat} {positions : List (Nat × Nat)}
    (checked : checkReplayCodeOffsets codes positions = true) {expected : Nat}
    (listed : expected ∈ positions.map Prod.snd) : expected ∈ codes := by
  induction positions generalizing codes with
  | nil => simp at listed
  | cons position tail ih =>
    cases position with
    | mk offset code =>
      simp only [checkReplayCodeOffsets] at checked
      split at checked
      · contradiction
      · rename_i head rest dropped
        obtain ⟨eq, checkTail⟩ := Bool.and_eq_true_iff.mp checked
        have suffix : (head :: rest).Sublist codes := dropped ▸ List.drop_sublist offset codes
        rcases List.mem_cons.mp listed with rfl | inTail
        · exact suffix.subset (by simp [beq_iff_eq.mp eq])
        · exact suffix.subset (ih checkTail inTail)

/-- Validate replay-code membership by traversing the combined code table once. -/
theorem checkCodes_of_code_offsets {replays : ShorteningTable 4} {entries : List (List Nat × List Nat)}
    {positions : List (Nat × Nat)}
    (checked : checkReplayCodeOffsets ((replays.map fun entry => replayWordCode entry.1) ++
      words.map replayWordCode) positions = true)
    (complete : ((entries.map Prod.snd).flatten.all fun code => (positions.map Prod.snd).contains code) = true) :
    checkCodes replays entries = true := by
  apply List.all_eq_true.mpr
  intro code listed
  exact List.contains_iff_mem.mpr (mem_of_checkReplayCodeOffsets checked
    (List.contains_iff_mem.mp (List.all_eq_true.mp complete code listed)))

end Jones.FourteenCrossing.FiveBandCases
