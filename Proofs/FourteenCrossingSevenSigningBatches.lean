import Proofs.FourteenCrossingProfileBatches
import Proofs.BandMarkovReplay

/-! Fixed-suffix exact Jones batches for a seven-strand representative. -/

namespace Jones.FourteenCrossing

open AdjacentProjection BoundaryMatchingTransfer BraidRunSigns OverlapPartition ThirteenCrossing

/-- Run-constant suffixes compatible with the boundary signs for the full order. -/
def sevenSigningSuffixes (order : List Nat) (cut : Nat) : List (BraidWord 6) :=
  let indices := decodeIndices 6 order
  (signings (indices.drop cut)).filter (checkPartialEnds indices)

def sevenExactBatch (order : List Nat) (cut : Nat) (suffix : BraidWord 6) : List (BraidWord 6) :=
  (unitSigningsAtTwoEndingWith Strands7.packedModel ((decodeIndices 6 order).take cut) suffix).filter
    fun w => firstPositive w && constantRuns w && checkEnds w

theorem mem_sevenExactBatch {order : List Nat} (cut : Nat) {hints : List LoweringHint}
    {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 order hints)
    (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    ∃ suffix ∈ sevenSigningSuffixes order cut, w ∈ sevenExactBatch order cut suffix := by
  have listed := mem_signedPackedCandidates_inputs (.inr rfl) eligible
  have signs := signedCandidatesWithSlots_runSigns listed
  have correct := signedCandidatesWithSlots_indices listed
  obtain ⟨positive,ends⟩ := signedCandidatesWithSlots_endChecks listed
  refine ⟨w.drop cut,List.mem_filter.mpr ⟨drop_mem_signings signs cut,?_⟩,?_⟩
  · rw [← correct]
    exact checkPartialEnds_drop w cut ends
  apply List.mem_filter.mpr
  constructor
  · have pass := unitAtTwo_of_unit Strands7.model Strands7.vertical Strands7.closes_le
      Strands7.loops_le_one w unit
    rw [← List.take_append_drop cut w] at pass
    have member := mem_unitSigningsAtTwoEndingWith Strands7.model (w.take cut) (w.drop cut) pass
    rw [Strands7.packedModel_eq]
    simpa only [List.take_append_drop,List.map_take,correct] using member
  · simp only [positive,constantRuns_of_mem_signings signs,ends,Bool.and_self]

inductive SevenReplay where
  | artin (edits : List BraidMarkovReplay.Edit)
  | band (reverse : Bool) (conjugator : BraidWord 6) (seed : BandMarkovReplay.Word)
      (edits : List BandMarkovReplay.Edit)

structure SevenShortening where
  source : BraidWord 6
  replay : SevenReplay

def SevenShortening.check (entry : SevenShortening) : Bool :=
  match entry.replay with
  | .artin edits => BraidMarkovReplay.checkTo ⟨6,entry.source⟩ shorteningTarget edits
  | .band reverse conjugator seed edits =>
    let source := if reverse then entry.source.reverse else entry.source
    BandMarkovReplay.checkFrom source conjugator seed shorteningTarget edits

private theorem detect_at_reached (start : Braid)
    (target : ∃ b, MarkovEquivalent start b ∧ shorteningTarget b = true)
    (knot : IsKnot start) (unit : jonesCoefficient start = oneCoefficient) : IsUnknot start := by
  obtain ⟨b,move,reached⟩ := target
  exact move.trans (detects_at_shorteningTarget b reached (SingletonCut.isKnot_of_markov move knot)
    ((jonesCoefficient_markov move).symm.trans unit))

open BraidOrderSymmetry in
theorem SevenShortening.sound (entry : SevenShortening) (checked : entry.check = true)
    (knot : IsKnot ⟨6,entry.source⟩) (unit : jonesCoefficient ⟨6,entry.source⟩ = oneCoefficient) :
    IsUnknot ⟨6,entry.source⟩ := by
  rcases entry with ⟨source,steps⟩
  cases steps with
  | artin edits => exact detect_at_reached _ (BraidMarkovReplay.checkTo_sound checked) knot unit
  | band reverse conjugator seed edits =>
    cases reverse
    · exact detect_at_reached _ (BandMarkovReplay.checkFrom_sound checked) knot unit
    · let b : Braid := ⟨6,source⟩
      apply (isUnknot_reverseWord_iff b).mp
      exact detect_at_reached (reverseWord b) (BandMarkovReplay.checkFrom_sound checked)
        ((isKnot_reverseWord_iff b).mpr knot) ((jonesCoefficient_reverseWord b).trans unit)

def sevenShorteningCodes (replays : List SevenShortening) (pending : List (BraidWord 6)) : List Nat :=
  (replays.map fun entry => replayWordCode entry.source) ++ pending.map replayWordCode

def checkSevenExactBatch (order : List Nat) (cut : Nat) (suffixes : List (BraidWord 6))
    (codes : List Nat) (i : Nat) : Bool :=
  match suffixes[i]? with
  | none => false
  | some suffix => (sevenExactBatch order cut suffix).all fun w => codes.contains (replayWordCode w)

theorem reduces_of_sevenExactBatches {order : List Nat} {cut : Nat} {suffixes : List (BraidWord 6)}
    {replays : List SevenShortening} {pending : List (BraidWord 6)}
    (validReplays : replays.all SevenShortening.check = true)
    (suffixes_eq : sevenSigningSuffixes order cut = suffixes)
    (checked : (List.range suffixes.length).all
      (checkSevenExactBatch order cut suffixes (sevenShorteningCodes replays pending)) = true)
    {hints : List LoweringHint} {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 order hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) :
    IsUnknot ⟨6,w⟩ ∨ w ∈ pending := by
  obtain ⟨suffix,member,batchMember⟩ := mem_sevenExactBatch cut eligible unit
  rw [suffixes_eq] at member
  obtain ⟨i,entry⟩ := List.mem_iff_getElem?.mp member
  have within := (List.getElem?_eq_some_iff.mp entry).1
  have valid := List.all_eq_true.mp checked i (List.mem_range.mpr within)
  unfold checkSevenExactBatch at valid
  rw [entry] at valid
  have code := List.contains_iff_mem.mp (List.all_eq_true.mp valid w batchMember)
  rcases List.mem_append.mp code with solved | remaining
  · obtain ⟨certificate,listed,equal⟩ := List.mem_map.mp solved
    have source := replayWordCode_injective equal
    subst w
    exact .inl (certificate.sound (List.all_eq_true.mp validReplays _ listed) knot unit)
  · obtain ⟨v,listed,equal⟩ := List.mem_map.mp remaining
    obtain rfl := replayWordCode_injective equal
    exact .inr listed

theorem detects_of_sevenExactBatches {order : List Nat} {cut : Nat} {suffixes : List (BraidWord 6)}
    {replays : List SevenShortening} (validReplays : replays.all SevenShortening.check = true)
    (suffixes_eq : sevenSigningSuffixes order cut = suffixes)
    (checked : (List.range suffixes.length).all
      (checkSevenExactBatch order cut suffixes (sevenShorteningCodes replays [])) = true)
    {hints : List LoweringHint} {w : BraidWord 6} (eligible : w ∈ signedPackedCandidates 6 order hints)
    (knot : IsKnot ⟨6,w⟩) (unit : jonesCoefficient ⟨6,w⟩ = oneCoefficient) : IsUnknot ⟨6,w⟩ := by
  rcases reduces_of_sevenExactBatches validReplays suffixes_eq checked eligible knot unit with done | pending
  · exact done
  · exact (List.not_mem_nil pending).elim

end Jones.FourteenCrossing
