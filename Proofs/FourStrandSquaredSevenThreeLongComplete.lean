import Proofs.FourStrandSquaredSevenTwoLongDetection
import Proofs.FourStrandSquaredSevenThreeLongCertified

/-! Jones detection for seven alternating squared runs with at most three
runs of more than two squares. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- All representatives for three longer runs have checked exclusions. -/
theorem sevenThreeLongRemainingRepresentatives_eq_nil : sevenThreeLongRemainingRepresentatives = [] := by
  decide +kernel

/-- Seven alternating squared runs with exactly three longer runs cannot
have unit Jones in either generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_exactly_three_long
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  refine normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_remaining_exclusions
    ?_ v a b c d e f g alt positive count factor
  intro i j k mem
  simp [sevenThreeLongRemainingRepresentatives_eq_nil] at mem

/-- Seven alternating squared runs with at most three longer runs cannot
have unit Jones in either generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_three_long
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  by_cases two : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 2
  · exact normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_two_long
      v a b c d e f g alt positive two factor
  exact normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_exactly_three_long
    v a b c d e f g alt positive (by omega) factor

/-- Through six alternating squared runs, or seven with at most three
longer runs, unit Jones implies the normalized fifth power is unknotted. -/
theorem normalized_fifthPower_isUnknot_of_squared_at_most_seven_runs_at_most_three_long
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (length : (first::rest).length ≤ 7) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (short : (first::rest).length=7 → ((first::rest).filter fun r => 2 < r.copies).length ≤ 3)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  by_cases earlier : (first::rest).length ≤ 6
  · exact normalized_fifthPower_isUnknot_of_squared_at_most_six_runs v first rest alt earlier positive factor unit
  have exactLength : rest.length = 6 := by simp at length earlier; omega
  obtain _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tail⟩⟩⟩⟩⟩⟩ := rest
  all_goals simp at exactLength
  subst tail
  exact False.elim (normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_three_long
    v first b c d e f g alt positive (short rfl) factor unit)

/-- The three-long-run detection theorem also holds for the negative reference. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_at_most_seven_runs_at_most_three_long
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (length : (first::rest).length ≤ 7) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (short : (first::rest).length=7 → ((first::rest).filter fun r => 2 < r.copies).length ≤ 3)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro _ mirroredUnit
  exact normalized_fifthPower_isUnknot_of_squared_at_most_seven_runs_at_most_three_long (v.map Crossing.mirror)
    first rest alt length positive short factor mirroredUnit

end Jones.TL₄.FoldKernelTransfer
