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

private def bulkReplays : List ReplayRecipe :=
  [bulkPart00, bulkPart01, bulkPart02, bulkPart03, bulkPart04, bulkPart05, bulkPart06, bulkPart07,
    bulkPart08, bulkPart09, bulkPart10, bulkPart11, bulkPart12, bulkPart13, bulkPart14, bulkPart15].flatten

private theorem bulkReplays_checked : bulkReplays.all checkReplayRecipe = true := by
  simp only [bulkReplays, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    bulkPart00_checked, bulkPart01_checked, bulkPart02_checked, bulkPart03_checked,
    bulkPart04_checked, bulkPart05_checked, bulkPart06_checked, bulkPart07_checked,
    bulkPart08_checked, bulkPart09_checked, bulkPart10_checked, bulkPart11_checked,
    bulkPart12_checked, bulkPart13_checked, bulkPart14_checked, bulkPart15_checked,
    Bool.true_and]

/-- Words returned to a known class by the bulk Artin and flype search. -/
def bulkReplayed : List (BraidWord 4) := bulkReplays.map replayWord

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem bulkReplayed_length : bulkReplayed.length = 3906 := by decide +kernel

/-- All recorded survivors of the modular scan, including the hard cases. -/
def modularReplayed : List (BraidWord 4) := bulkReplayed ++ fullOrderResiduals

theorem modularReplayed_length : modularReplayed.length = 3927 := by
  simp [modularReplayed, bulkReplayed_length, fullOrderResiduals_length]

theorem isUnknot_of_modularReplay {w : BraidWord 4}
    (listed : w ∈ modularReplayed) (knot : IsKnot ⟨4,w⟩)
    (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  rcases List.mem_append.mp listed with common | residual
  · obtain ⟨row, member, rfl⟩ := List.mem_map.mp common
    exact isUnknot_of_checkReplayRecipe (List.all_eq_true.mp bulkReplays_checked row member) knot unit
  · exact fullOrderResiduals_isUnknot residual knot unit

end Jones.FiveStrandTwelve
