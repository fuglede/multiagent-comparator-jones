import Proofs.KhovanovParity
import Proofs.LaurentAtOne

/-! Weighted sums of signed Khovanov bidegrees. -/

namespace Jones.Khovanov

open SparseLaurent

def weightedEuler (basis : BigradedBasis) (weight : Int → Int) : Int :=
  (basis.map (fun g => paritySign g.1 * weight g.2)).sum

theorem weightedEuler_append (a b : BigradedBasis) (w : Int → Int) :
    weightedEuler (a ++ b) w = weightedEuler a w + weightedEuler b w := by
  simp only [weightedEuler, List.map_append, List.sum_append_int]

theorem weightedEuler_perm {a b : BigradedBasis} (perm : a.Perm b) (w : Int → Int) :
    weightedEuler a w = weightedEuler b w := by
  simp only [weightedEuler, List.sum_eq_foldr]
  exact (perm.map _).foldr_eq' (fun x _ y _ z => by omega) 0

private def eulerTerms (basis : BigradedBasis) : Polynomial :=
  basis.map fun g => (g.2, paritySign g.1)

private theorem eulerTerms_coefficient (basis : BigradedBasis) (q : Int) :
    coefficient (eulerTerms basis) q = rankEulerCoefficient basis q := by
  induction basis with
  | nil => rfl
  | cons g basis ih =>
    change (if q = g.2 then paritySign g.1 else 0) + coefficient (eulerTerms basis) q = _
    rw [ih]
    by_cases atQuantum : g.2 = q
    · subst q
      by_cases even : g.1 % 2 = 0
      · simp [rankEulerCoefficient, parityRank, paritySign, even] <;> omega
      · have odd : g.1 % 2 = 1 := by omega
        simp [rankEulerCoefficient, parityRank, paritySign, odd] <;> omega
    · simp [rankEulerCoefficient, parityRank, atQuantum, Ne.symm atQuantum]

private theorem weightedEuler_eq_weightedSum (basis : BigradedBasis) (w : Int → Int) :
    weightedEuler basis w = weightedSum (eulerTerms basis) w := by
  simp [weightedEuler, weightedSum, eulerTerms, List.map_map, Function.comp_def]

/-- When the graded Euler polynomial is the unit, every signed weighted
sum equals the weight of degree zero. -/
theorem weightedEuler_unit (basis : BigradedBasis) (unit : rankEulerCoefficient basis = oneCoefficient)
    (weight : Int → Int) : weightedEuler basis weight = weight 0 := by
  have coefficients : coefficient (eulerTerms basis) = coefficient [(0,1)] := by
    funext q
    rw [eulerTerms_coefficient,unit]
    simp [oneCoefficient,coefficient]
  rw [weightedEuler_eq_weightedSum,weightedSum_congr coefficients]
  simp [weightedSum]

end Jones.Khovanov
