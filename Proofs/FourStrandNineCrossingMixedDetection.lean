import Proofs.FourStrandNineCrossingBoundary
import Proofs.FourStrandJonesTrace

/-!
# Jones detects the mixed doubled boundary case at nine crossings
-/

namespace Jones.FourStrandNineCrossing

/-- Every profile in the mixed doubled boundary form fails the unit
Jones trace condition at bracket parameter two. -/
theorem mixedBoundaryProfile_nonunit (i k : Fin 3)
    (ends : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0)) (s p q extra : Sign) :
    jonesCoefficient ⟨3,mixedBoundaryProfile i k s p q extra⟩ ≠ oneCoefficient := by
  intro unit
  have constraint := TL₄.unitJones_trace_constraint 2 (by decide)
    (mixedBoundaryProfile i k s p q extra) unit
  clear unit
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    cases s <;> cases p <;> cases q <;> cases extra <;>
    revert constraint <;> decide +kernel

/-- A nine-crossing four-strand knot with a mixed doubled boundary and
at most four middle crossings has unit Jones only if it is an unknot. -/
theorem detects_of_mixed_double_boundary (w : BraidWord 3) (i k : Fin 3)
    (ends : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0))
    (knot : IsKnot ⟨3,w⟩) (len : w.length = 9)
    (twice : (w.map Crossing.index).count i = 2)
    (middle : (w.map Crossing.index).count 1 ≤ 4)
    (mixed : ¬ ∃ s : Sign, ∀ c ∈ w, c.index = i → c.sign = s)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : IsUnknot ⟨3,w⟩ := by
  rcases mixed_boundary_sign_profiles w i k ends knot len twice middle mixed with reduction | profile
  · obtain ⟨small,width,_,move⟩ := reduction
    exact move.trans (TL₃.detectsUnknot_of_gaps_le_two small (by omega)
      ((jonesCoefficient_markov move).symm.trans unit))
  · obtain ⟨s,p,q,extra,move⟩ := profile
    exact False.elim (mixedBoundaryProfile_nonunit i k ends s p q extra
      ((jonesCoefficient_markov move).symm.trans unit))

end Jones.FourStrandNineCrossing
