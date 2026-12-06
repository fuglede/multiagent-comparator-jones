import Proofs.FiveStrandTwelveBulkReplays.Part00
import Proofs.FiveStrandTwelveBulkReplays.Part01
import Proofs.FiveStrandTwelveBulkReplays.Part02
import Proofs.FiveStrandTwelveBulkReplays.Part03
import Proofs.FiveStrandTwelveBulkReplays.Part04
import Proofs.FiveStrandTwelveBulkReplays.Part05
import Proofs.FiveStrandTwelveBulkReplays.Part06
import Proofs.FiveStrandTwelveBulkReplays.Part07
import Proofs.FiveStrandTwelveBulkReplays.Part08
import Proofs.FiveStrandTwelveBulkReplays.Part09
import Proofs.FiveStrandTwelveBulkReplays.Part10
import Proofs.FiveStrandTwelveBulkReplays.Part11
import Proofs.FiveStrandTwelveBulkReplays.Part12
import Proofs.FiveStrandTwelveBulkReplays.Part13
import Proofs.FiveStrandTwelveBulkReplays.Part14
import Proofs.FiveStrandTwelveBulkReplays.Part15
import Proofs.FiveStrandTwelveFullOrderResiduals

/-! Checked replays for the twelve-crossing modular diagnostic output. -/
namespace Jones.FiveStrandTwelve

private def bulkReplaySegments : List (Nat × List ReplayRecipe) := [
  (255, bulkPart00), (236, bulkPart01), (256, bulkPart02), (173, bulkPart03),
  (245, bulkPart04), (223, bulkPart05), (248, bulkPart06), (211, bulkPart07),
  (217, bulkPart08), (275, bulkPart09), (256, bulkPart10), (268, bulkPart11),
  (260, bulkPart12), (283, bulkPart13), (291, bulkPart14), (209, bulkPart15)
]

private def bulkReplays : List ReplayRecipe := (bulkReplaySegments.map Prod.snd).flatten

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem bulkReplaySegmentSizes :
    bulkReplaySegments.all (fun segment => segment.2.length == segment.1) = true := by
  decide +kernel

private theorem length_flatten_segments (segments : List (Nat × List α))
    (sizes : ∀ segment ∈ segments, segment.2.length = segment.1) :
    ((segments.map Prod.snd).flatten).length = (segments.map Prod.fst).sum := by
  induction segments with
  | nil => rfl
  | cons segment remaining ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons]
    rw [sizes _ List.mem_cons_self, ih (fun s listed => sizes s (List.mem_cons_of_mem _ listed))]

private theorem bulkReplays_checked : bulkReplays.all checkReplayRecipe = true := by
  simp only [bulkReplays, bulkReplaySegments, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.all_append, List.all_nil,
    bulkPart00_checked, bulkPart01_checked, bulkPart02_checked, bulkPart03_checked,
    bulkPart04_checked, bulkPart05_checked, bulkPart06_checked, bulkPart07_checked,
    bulkPart08_checked, bulkPart09_checked, bulkPart10_checked, bulkPart11_checked,
    bulkPart12_checked, bulkPart13_checked, bulkPart14_checked, bulkPart15_checked,
    Bool.true_and]

/-- Words returned to a known class by the bulk Artin and flype search. -/
def bulkReplayed : List (BraidWord 4) := bulkReplays.map replayWord

theorem bulkReplayed_length : bulkReplayed.length = 3906 := by
  rw [bulkReplayed, List.length_map, bulkReplays, length_flatten_segments]
  · rfl
  · intro segment listed
    exact beq_iff_eq.mp (List.all_eq_true.mp bulkReplaySegmentSizes segment listed)

/-- All recorded survivors of the modular scan, including the hard cases. -/
def modularReplayed : List (BraidWord 4) := bulkReplayed ++ fullOrderResiduals

theorem modularReplayed_length : modularReplayed.length = 3927 := by
  simp [modularReplayed, bulkReplayed_length, fullOrderResiduals_length]

private def segmentAt : List (Nat × List α) → Nat → Option α
  | [], _ => none
  | (size, values) :: remaining, i =>
    if i < size then values[i]? else segmentAt remaining (i-size)

private theorem segmentAt_eq (segments : List (Nat × List α)) (i : Nat)
    (sizes : ∀ segment ∈ segments, segment.2.length = segment.1) :
    segmentAt segments i = ((segments.map Prod.snd).flatten)[i]? := by
  induction segments generalizing i with
  | nil => rfl
  | cons segment remaining ih =>
    obtain ⟨size, values⟩ := segment
    have length : values.length = size := sizes (size, values) List.mem_cons_self
    simp only [segmentAt, List.map_cons, List.flatten_cons]
    split
    next inside => rw [List.getElem?_append_left (by omega)]
    next outside =>
      rw [List.getElem?_append_right (by omega), length]
      exact ih _ (fun segment listed => sizes segment (List.mem_cons_of_mem _ listed))

/-- Index the replay catalog by skipping entire chunks using their checked lengths. -/
def modularReplayedAt (i : Nat) : Option (BraidWord 4) :=
  if i < 3906 then (segmentAt bulkReplaySegments i).map replayWord
  else fullOrderResiduals[i-3906]?

theorem modularReplayedAt_eq (i : Nat) : modularReplayedAt i = modularReplayed[i]? := by
  unfold modularReplayedAt modularReplayed
  split
  next inside =>
    rw [List.getElem?_append_left (by simpa only [bulkReplayed_length] using inside),
      bulkReplayed, List.getElem?_map]
    apply congrArg (Option.map replayWord)
    apply segmentAt_eq
    intro segment listed
    exact beq_iff_eq.mp (List.all_eq_true.mp bulkReplaySegmentSizes segment listed)
  next outside =>
    rw [List.getElem?_append_right (by simpa only [bulkReplayed_length] using Nat.le_of_not_gt outside),
      bulkReplayed_length]

theorem isUnknot_of_modularReplay {w : BraidWord 4}
    (listed : w ∈ modularReplayed) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  rcases List.mem_append.mp listed with common | residual
  · obtain ⟨row, member, rfl⟩ := List.mem_map.mp common
    exact isUnknot_of_checkReplayRecipe (List.all_eq_true.mp bulkReplays_checked row member) knot unit
  · exact fullOrderResiduals_isUnknot residual knot unit

end Jones.FiveStrandTwelve
