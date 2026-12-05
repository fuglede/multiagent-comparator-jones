import Proofs.JonesCoefficientSupport
import Proofs.JonesMarkovInvariance
import Proofs.KhovanovEuler

namespace Jones.Khovanov.SmallRank

/-- An Euler characteristic of absolute value one forces odd total rank. -/
theorem odd_rank_of_euler_at_one (evenRank oddRank : Nat)
    (eulerAtOne : ((evenRank : Int) - oddRank).natAbs = 1) :
    (evenRank + oddRank) % 2 = 1 := by
  omega

/-- Either oriented two-braid trefoil representative has nonunit Jones polynomial. -/
theorem jones_nonunit_of_trefoil {b : Braid} {sign : Sign}
    (trefoil : MarkovEquivalent b ⟨1, List.replicate 3 ⟨0, sign⟩⟩) :
    jonesCoefficient b ≠ oneCoefficient := by
  rw [jonesCoefficient_markov trefoil]
  intro unit
  have check := (CoefficientSupport.checkUnitJones_eq_true_iff _).2 unit
  cases sign <;> contradiction

/-- The finite specialization at `t = -1` of the coefficients at exponents
divisible by four in the bracket variable `A`, with `t = A⁻⁴`. The support
interval bounds the two nonconstant sums. -/
def jonesAtMinusOne (b : Braid) : Int :=
  let (lo, hi) := CoefficientSupport.exponentInterval b
  jonesCoefficient b 0 +
    ((List.range (lo.natAbs / 4)).map fun (k : Nat) =>
      paritySign ((k : Int) + 1) * jonesCoefficient b (-4 * ((k : Int) + 1))).sum +
    ((List.range (hi.natAbs / 4)).map fun (k : Nat) =>
      paritySign ((k : Int) + 1) * jonesCoefficient b (4 * ((k : Int) + 1))).sum

theorem jonesAtMinusOne_eq_one_of_unit (b : Braid)
    (unit : jonesCoefficient b = oneCoefficient) : jonesAtMinusOne b = 1 := by
  have neg (k : Nat) : oneCoefficient (-4 * ((k : Int) + 1)) = 0 := by
    simp [oneCoefficient, show -4 * ((k : Int) + 1) ≠ 0 by omega]
  have pos (k : Nat) : oneCoefficient (4 * ((k : Int) + 1)) = 0 := by
    simp [oneCoefficient, show 4 * ((k : Int) + 1) ≠ 0 by omega]
  have zero : oneCoefficient 0 = 1 := rfl
  simp [jonesAtMinusOne, unit, neg, pos, zero, List.map_const']

/-- The value at `-1` of a symmetric Alexander polynomial with coefficients
`outer` in degrees `±g`, `inner` in degrees `±(g - 1)`, and `center` in degree zero. -/
def fiveTermAlexanderAtMinusOne (g outer inner center : Int) : Int :=
  center + 2 * outer * paritySign g + 2 * inner * paritySign (g - 1)

/-- Normalization at one makes the central coefficient one and the other
two coefficients opposite. The genus and leading sign can each affect the
signed value at minus one. -/
theorem fiveTermAlexander_determinant (g outer inner center : Int)
    (outerSign : outer = 1 ∨ outer = -1) (innerSign : inner = 1 ∨ inner = -1)
    (centerSign : center = 1 ∨ center = -1) (atOne : center + 2 * outer + 2 * inner = 1) :
    (fiveTermAlexanderAtMinusOne g outer inner center).natAbs = 3 ∨
      (fiveTermAlexanderAtMinusOne g outer inner center).natAbs = 5 := by
  have hc : center = 1 := by omega
  have opposites : inner = -outer := by omega
  have adjacent : paritySign (g - 1) = -paritySign g := by
    unfold paritySign
    split <;> split <;> first | rfl | omega
  rw [fiveTermAlexanderAtMinusOne, hc, opposites, adjacent]
  rcases outerSign with h | h <;> rw [h] <;> unfold paritySign <;> split <;> decide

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
private theorem alternatingDeterminant_cases (g : Nat) :
    let d := (1 + 4 * (if g % 2 = 0 then (1 : Int) else -1)).natAbs
    d = 3 ∨ d = 5 := by
  dsimp only
  split <;> decide

/-- All rank loss in a spectral sequence over a field is twice the sum of
differential ranks. Of the rank-five alternatives, determinant one
leaves the Alexander-polynomial-one case. -/
private theorem rank_five_case_of_determinants
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) (rank khRank determinant : Nat) (odd : rank % 2 = 1)
    (pageDifferentials : List Nat) (rankBalance : khRank = rank + 2 * pageDifferentials.sum)
    (small : khRank ≤ 5) (alexanderUnit : Prop)
    (rankOneDetects : IsKnot b → rank = 1 → IsUnknot b)
    (rankThreeNonunit : IsKnot b → rank = 3 → jonesCoefficient b ≠ oneCoefficient)
    (unitForcesDetOne : IsKnot b → jonesCoefficient b = oneCoefficient → determinant = 1)
    (rankFiveClassification : IsKnot b → rank = 5 →
      alexanderUnit ∨ determinant = 3 ∨ determinant = 5) :
    rank = 5 ∧ khRank = 5 ∧ (∀ r ∈ pageDifferentials, r = 0) ∧ alexanderUnit := by
  have h := instantonRank_ge_five b knot unit nontrivial rank odd rankOneDetects rankThreeNonunit
  have hRank : rank = 5 := by omega
  have hKh : khRank = 5 := by omega
  have hSum : pageDifferentials.sum = 0 := by omega
  refine ⟨hRank, hKh, List.sum_eq_zero_iff_forall_eq_nat.mp hSum, ?_⟩
  have detOne := unitForcesDetOne knot unit
  rcases rankFiveClassification knot hRank with alexander | detThree | detFive
  · exact alexander
  · omega
  · omega

/-- Rank-five obstruction using the normalized alternating Alexander formula. -/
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
  apply rank_five_case_of_determinants b knot unit nontrivial rank khRank determinant odd
    pageDifferentials rankBalance small alexanderUnit rankOneDetects rankThreeNonunit unitForcesDetOne
  intro isKnot rankFive
  rcases rankFiveClassification isKnot rankFive with alexander | detFive | ⟨g, detAlternating⟩
  · exact Or.inl alexander
  · exact Or.inr (Or.inr detFive)
  · exact Or.inr (detAlternating ▸ alternatingDeterminant_cases g)

/-- The rank-five obstruction with the Euler characteristic, trefoil
classification, and Alexander coefficients supplied by the geometric inputs. -/
theorem rank_five_case_of_instanton_classification
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (nontrivial : ¬ IsUnknot b) (evenRank oddRank khRank determinant : Nat)
    (eulerAtOne : ((evenRank : Int) - oddRank).natAbs = 1)
    (pageDifferentials : List Nat) (rankBalance : khRank = evenRank + oddRank + 2 * pageDifferentials.sum)
    (small : khRank ≤ 5) (alexanderUnit : Prop)
    (rankOneDetects : IsKnot b → evenRank + oddRank = 1 → IsUnknot b)
    (rankThreeTrefoil : IsKnot b → evenRank + oddRank = 3 →
      ∃ s : Sign, MarkovEquivalent b ⟨1, List.replicate 3 ⟨0, s⟩⟩)
    (jonesDeterminant : IsKnot b → determinant = (jonesAtMinusOne b).natAbs)
    (rankFiveClassification : IsKnot b → evenRank + oddRank = 5 →
      alexanderUnit ∨ determinant = 5 ∨
        ∃ g outer inner center : Int,
          (outer = 1 ∨ outer = -1) ∧ (inner = 1 ∨ inner = -1) ∧ (center = 1 ∨ center = -1) ∧
          center + 2 * outer + 2 * inner = 1 ∧
          determinant = (fiveTermAlexanderAtMinusOne g outer inner center).natAbs) :
    evenRank + oddRank = 5 ∧ khRank = 5 ∧ (∀ r ∈ pageDifferentials, r = 0) ∧ alexanderUnit := by
  apply rank_five_case_of_determinants b knot unit nontrivial (evenRank + oddRank) khRank determinant
    (odd_rank_of_euler_at_one evenRank oddRank eulerAtOne) pageDifferentials rankBalance small
    alexanderUnit rankOneDetects
  · intro isKnot rankThree
    obtain ⟨_, trefoil⟩ := rankThreeTrefoil isKnot rankThree
    exact jones_nonunit_of_trefoil trefoil
  · intro isKnot jonesUnit
    rw [jonesDeterminant isKnot, jonesAtMinusOne_eq_one_of_unit b jonesUnit]
    rfl
  · intro isKnot rankFive
    rcases rankFiveClassification isKnot rankFive with alexander | detFive |
      ⟨g, outer, inner, center, ho, hi, hc, atOne, det⟩
    · exact Or.inl alexander
    · exact Or.inr (Or.inr detFive)
    · exact Or.inr (det ▸ fiveTermAlexander_determinant g outer inner center ho hi hc atOne)

end Jones.Khovanov.SmallRank
