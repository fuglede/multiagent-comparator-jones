import Proofs.FourteenCrossingSevenSigningBatches
import Proofs.FourteenCrossingProfiles.FiveStemBatches

/-! Packed residue checks for seven-strand orders with lowering hints. -/

namespace Jones.FourteenCrossing

open AdjacentProjection BoundaryMatchingTransfer ThirteenCrossing

/-- The words that still need a residue check after looking up their codes. -/
def sevenWordsWithoutCodes (order codes : List Nat) : List (BraidWord 6) :=
  (signedCandidatesWithSlots 6 order (loweringHints (decodeIndices 6 order))).filter fun w =>
    !codes.contains (replayWordCode w)

def sevenSigningsFromMasks (order masks : List Nat) : List (BraidWord 6) :=
  let indexed := (decodeIndices 6 order).zipIdx
  masks.map fun mask => indexed.map fun (index, position) =>
    ⟨index, if mask.testBit position then .negative else .positive⟩

def checkSevenPackedSlice (order : List Nat) (words : List (BraidWord 6))
    (slice : Nat × Nat) : Bool :=
  packedRejectsAllAtTwo Strands7.packedModel (decodeIndices 6 order)
    ((words.drop slice.1).take slice.2)

theorem codeCovered_of_sevenPackedSlices {order codes sizes : List Nat} {words : List (BraidWord 6)}
    (declared : sevenWordsWithoutCodes order codes = words)
    (enough : words.length ≤ sizes.sum)
    (checked : (consecutiveSlices 0 sizes).all (checkSevenPackedSlice order words) = true)
    {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order))) :
    replayWordCode w ∈ codes := by
  by_cases hit : replayWordCode w ∈ codes
  · exact hit
  exfalso
  change w ∈ packedUnitAtTwoForModelSparse Strands7.packedModel (decodeIndices 6 order)
    (signedCandidatesWithSlots 6 order (loweringHints (decodeIndices 6 order))) at eligible
  rw [Strands7.packedModel_eq] at eligible
  obtain ⟨member, residue⟩ := (mem_packedUnitAtTwoForModelSparse_iff Strands7.model
    Strands7.loops_le_one Strands7.capLoop_fixed (fun _ hw => signedCandidatesWithSlots_indices hw) w).mp eligible
  let slices := consecutiveSlices 0 sizes
  let rows : Nat × Nat → List (BraidWord 6) := fun (start, width) => (words.drop start).take width
  have missed : w ∈ words := declared ▸ List.mem_filter.mpr ⟨member, by simpa using hit⟩
  have split : (slices.map rows).flatten = words := by
    dsimp only [slices, rows]
    rw [consecutiveSlices_flatten, List.drop_zero]
    exact List.take_of_length_le enough
  rw [← split, ← List.flatMap_def] at missed
  obtain ⟨slice, selected, contained⟩ := List.mem_flatMap.mp missed
  have conforms (v : BraidWord 6) (h : v ∈ rows slice) : v.map Crossing.index = decodeIndices 6 order := by
    have listed : v ∈ sevenWordsWithoutCodes order codes :=
      declared.symm ▸ List.mem_of_mem_drop (List.mem_of_mem_take h)
    exact signedCandidatesWithSlots_indices (List.mem_filter.mp listed).1
  have check := List.all_eq_true.mp checked _ selected
  unfold checkSevenPackedSlice at check
  rw [Strands7.packedModel_eq] at check
  exact packedRejectsAllAtTwo_sound Strands7.model Strands7.loops_le_one Strands7.capLoop_fixed
    conforms check w ((mem_packedUnitAtTwoForModelSparse_iff Strands7.model Strands7.loops_le_one
      Strands7.capLoop_fixed conforms w).mpr ⟨contained, residue⟩)

theorem reduces_of_sevenPackedSlices {order sizes : List Nat}
    {replays : List SevenShortening} {pending words : List (BraidWord 6)}
    (validReplays : replays.all SevenShortening.check = true)
    (declared : sevenWordsWithoutCodes order (sevenShorteningCodes replays pending) = words)
    (enough : words.length ≤ sizes.sum)
    (checked : (consecutiveSlices 0 sizes).all (checkSevenPackedSlice order words) = true)
    {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 order (loweringHints (decodeIndices 6 order)))
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  rcases List.mem_append.mp (codeCovered_of_sevenPackedSlices declared enough checked eligible) with solved | pendingCode
  · obtain ⟨certificate, listed, same⟩ := List.mem_map.mp solved
    have source := replayWordCode_injective same
    subst w
    exact .inl (certificate.sound (List.all_eq_true.mp validReplays _ listed) knot unit)
  · obtain ⟨v, listed, same⟩ := List.mem_map.mp pendingCode
    obtain rfl := replayWordCode_injective same
    exact .inr listed

end Jones.FourteenCrossing
