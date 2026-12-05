import Proofs.FiveStrandTwelveFullOrderResiduals.Part0
import Proofs.FiveStrandTwelveFullOrderResiduals.Part1
import Proofs.FiveStrandTwelveFullOrderResiduals.Part2
import Proofs.FiveStrandTwelveFullOrderResiduals.Part3

/-! Checked residual words from the diagnostic twelve-crossing scan. -/
namespace Jones.FiveStrandTwelve

open FullOrder

private def residualReplays : List LongReplay := part0 ++ part1 ++ part2 ++ part3

private theorem residualReplays_checked : residualReplays.all acceptsLong = true := by
  simp only [residualReplays, List.all_append, part0_checked, part1_checked, part2_checked,
    part3_checked, Bool.true_and]

/-- The signed words remaining after the first Artin search on the unsigned cover. -/
def fullOrderResiduals : List (BraidWord 4) :=
  residualReplays.map fun row => wordFromLetters row.1

theorem fullOrderResiduals_length : fullOrderResiduals.length = 21 := by decide +kernel

/-- Each listed residual has a checked reduction to a known detection class. -/
theorem fullOrderResiduals_isUnknot {w : BraidWord 4} (listed : w ∈ fullOrderResiduals)
    (knot : IsKnot ⟨4,w⟩) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) : IsUnknot ⟨4,w⟩ := by
  obtain ⟨row, member, rfl⟩ := List.mem_map.mp listed
  have accepted := List.all_eq_true.mp residualReplays_checked row member
  obtain ⟨target, move, done⟩ := BraidMarkovReplay.checkTo_sound accepted
  have targetUnit := (jonesCoefficient_markov move).symm.trans unit
  simp only [replayTarget, Bool.or_eq_true, decide_eq_true_eq] at done
  rcases done with short | narrow
  · exact move.trans (FourStrandEleven.detects_for_word_length_le_eleven target short
      (SingletonCut.isKnot_of_markov move knot) targetUnit)
  · exact move.trans (TL₃.detectsUnknot_of_gaps_le_two target narrow targetUnit)

end Jones.FiveStrandTwelve
