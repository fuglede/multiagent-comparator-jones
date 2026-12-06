import Proofs.FourStrandSquaredSevenDetection
import Proofs.FourStrandSquaredSevenTwoLongCertificate

/-! Jones detection for seven alternating squared runs with at most two
runs of more than two squares. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- Seven alternating squared runs with at most two longer runs cannot
have unit Jones in either generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_two_long
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_of_two_long_certificate
    sevenTwoLongCertificate_checked v a b c d e f g alt positive count factor

/-- Through six alternating squared runs, or seven with at most two
longer runs, unit Jones implies the normalized fifth power is unknotted. -/
theorem normalized_fifthPower_isUnknot_of_squared_at_most_seven_runs_at_most_two_long
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (length : (first::rest).length ≤ 7) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (short : (first::rest).length=7 → ((first::rest).filter fun r => 2 < r.copies).length ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  by_cases earlier : (first::rest).length ≤ 6
  · exact normalized_fifthPower_isUnknot_of_squared_at_most_six_runs v first rest alt earlier positive factor unit
  have exactLength : rest.length = 6 := by simp at length earlier; omega
  obtain _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, tail⟩⟩⟩⟩⟩⟩ := rest
  all_goals simp at exactLength
  subst tail
  exact False.elim (normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_at_most_two_long
    v first b c d e f g alt positive (short rfl) factor unit)

/-- The two-long-run detection theorem also holds for the negative reference. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_at_most_seven_runs_at_most_two_long
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (length : (first::rest).length ≤ 7) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (short : (first::rest).length=7 → ((first::rest).filter fun r => 2 < r.copies).length ≤ 2)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro _ mirroredUnit
  exact normalized_fifthPower_isUnknot_of_squared_at_most_seven_runs_at_most_two_long (v.map Crossing.mirror)
    first rest alt length positive short factor mirroredUnit

end Jones.TL₄.FoldKernelTransfer
