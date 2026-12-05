import Statement

namespace Jones.Khovanov.SmallRank

/-- The rank-one and rank-three cases are ruled out for a counterexample by
the instanton unknot and trefoil detectors. The odd-rank input is the
ungraded Alexander Euler characteristic evaluated at one. -/
theorem instantonRank_ge_five
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) (rank : Nat) (odd : rank % 2 = 1)
    (rankOneDetects : IsKnot b → rank = 1 → IsUnknot b)
    (rankThreeNonunit : IsKnot b → rank = 3 → jonesCoefficient b ≠ oneCoefficient) :
    5 ≤ rank := by
  have notOne : rank ≠ 1 := fun r => nontrivial (rankOneDetects knot r)
  have notThree : rank ≠ 3 := fun r => rankThreeNonunit knot r unit
  omega

/-- The spectral-sequence rank inequality transfers the instanton bound
to reduced Khovanov homology. -/
theorem reducedKhovanovRank_ge_five
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) (rank khRank : Nat) (odd : rank % 2 = 1)
    (rankLe : rank ≤ khRank)
    (rankOneDetects : IsKnot b → rank = 1 → IsUnknot b)
    (rankThreeNonunit : IsKnot b → rank = 3 → jonesCoefficient b ≠ oneCoefficient) :
    5 ≤ khRank :=
  Nat.le_trans (instantonRank_ge_five b knot unit nontrivial rank odd rankOneDetects rankThreeNonunit)
    rankLe

/-- In the alternating five-term Alexander case, the two positive powers
and their negatives are in adjacent degrees. Evaluation at minus one
therefore has absolute value five or three. -/
private theorem alternatingDeterminant_ne_one (g : Nat) :
    (1 + 4 * (if g % 2 = 0 then (1 : Int) else -1)).natAbs ≠ 1 := by
  split <;> decide

/-- All rank loss in a spectral sequence over a field is twice the sum of
differential ranks. Of the rank-five alternatives, determinant one
leaves the Alexander-polynomial-one case. -/
theorem rank_five_case
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) (rank khRank determinant : Nat) (odd : rank % 2 = 1)
    (pageDifferentials : List Nat) (rankBalance : khRank = rank + 2 * pageDifferentials.sum)
    (small : khRank ≤ 5) (alexanderUnit : Prop)
    (rankOneDetects : IsKnot b → rank = 1 → IsUnknot b)
    (rankThreeNonunit : IsKnot b → rank = 3 → jonesCoefficient b ≠ oneCoefficient)
    (unitForcesDetOne : IsKnot b → jonesCoefficient b = oneCoefficient → determinant = 1)
    (rankFiveClassification : IsKnot b → rank = 5 →
      alexanderUnit ∨ determinant = 5 ∨
        ∃ g : Nat, determinant = (1 + 4 * (if g % 2 = 0 then (1 : Int) else -1)).natAbs) :
    rank = 5 ∧ khRank = 5 ∧ (∀ r ∈ pageDifferentials, r = 0) ∧ alexanderUnit := by
  have h := instantonRank_ge_five b knot unit nontrivial rank odd rankOneDetects rankThreeNonunit
  have hRank : rank = 5 := by omega
  have hKh : khRank = 5 := by omega
  have hSum : pageDifferentials.sum = 0 := by omega
  refine ⟨hRank, hKh, List.sum_eq_zero_iff_forall_eq_nat.mp hSum, ?_⟩
  have detOne := unitForcesDetOne knot unit
  rcases rankFiveClassification knot hRank with alexander | detFive | ⟨g, detAlternating⟩
  · exact alexander
  · omega
  · exact (alternatingDeterminant_ne_one g (detAlternating.symm.trans detOne)).elim

end Jones.Khovanov.SmallRank
