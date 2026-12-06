import Proofs.KhovanovRationalFilteredDecomposition
import Proofs.KhovanovRationalPolynomialSummands

/-! The bidegrees of the free generators and the positive-gap pairs
retain the signed Euler coefficients of the original finite basis. -/

namespace Jones.Khovanov.RationalFiltration

/-- Bidegrees read from a polynomial pivot decomposition. Each source
has a target one step higher in homological degree and twice its
exponent higher in quantum degree. -/
structure PolynomialPivotDegrees (r : Nat) {m : Nat} (powers : Fin m → Nat) where
  free : BigradedBasis
  free_length : free.length = r
  source : Fin m → Int × Int

namespace PolynomialPivotDegrees

variable {r m : Nat} {powers : Fin m → Nat}

def target (grades : PolynomialPivotDegrees r powers) (i : Fin m) : Int × Int :=
  ((grades.source i).1 + 1, (grades.source i).2 + 2 * (powers i : Int))

/-- The table left after discarding all gap-zero pairs. -/
def table (grades : PolynomialPivotDegrees r powers) : BigradedBasis :=
  grades.free ++ (List.ofFn fun i => [grades.source i, grades.target i]).flatten

def prepend (grades : PolynomialPivotDegrees r powers) (source : Int × Int) (exponent : Nat) :
    PolynomialPivotDegrees r (PolynomialSummands.prependPowers exponent powers) :=
  ⟨grades.free, grades.free_length, Fin.cases source grades.source⟩

theorem prepend_table (grades : PolynomialPivotDegrees r powers) (source : Int × Int) (exponent : Nat) :
    (grades.prepend source exponent).table.Perm
      ([source, (source.1 + 1, source.2 + 2 * (exponent : Int))] ++ grades.table) := by
  let pair := [source, (source.1 + 1, source.2 + 2 * (exponent : Int))]
  let tail := (List.ofFn fun i => [grades.source i, grades.target i]).flatten
  have split : (grades.prepend source exponent).table = grades.free ++ pair ++ tail := by
    unfold table
    rw [List.ofFn_succ]
    change grades.free ++ (pair ++ tail) = grades.free ++ pair ++ tail
    exact (List.append_assoc _ _ _).symm
  rw [split, show grades.table = grades.free ++ tail from rfl, ← List.append_assoc pair]
  exact (List.perm_append_comm (l₁ := grades.free) (l₂ := pair)).append_right tail

end PolynomialPivotDegrees

def degreeEulerTerm (g : Int × Int) (q : Int) : Int :=
  if g.2 = q then paritySign g.1 else 0

theorem rankEuler_sum (table : BigradedBasis) (q : Int) :
    rankEulerCoefficient table q = (table.map (fun g => degreeEulerTerm g q)).sum := by
  induction table with
  | nil => rfl
  | cons g rest ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    unfold rankEulerCoefficient parityRank degreeEulerTerm paritySign
    by_cases atQ : g.2 = q
    · by_cases even : g.1 % 2 = 0
      · simp [atQ, even]
        omega
      · have odd : g.1 % 2 = 1 := by omega
        simp [atQ, odd]
        omega
    · simp [atQ]

theorem rankEuler_append (a b : BigradedBasis) (q : Int) :
    rankEulerCoefficient (a ++ b) q = rankEulerCoefficient a q + rankEulerCoefficient b q := by
  simp only [rankEuler_sum, List.map_append, List.sum_append]

theorem rankEuler_perm {a b : BigradedBasis} (perm : a.Perm b) (q : Int) :
    rankEulerCoefficient a q = rankEulerCoefficient b q := by
  unfold rankEulerCoefficient parityRank
  rw [perm.countP_eq, perm.countP_eq]

theorem degreeEulerTerm_pair (g : Int × Int) (shift : Int) (q : Int) :
    rankEulerCoefficient [g, (g.1 + 1, g.2 + shift)] q =
      paritySign g.1 * ((if g.2 = q then 1 else 0) - (if g.2 + shift = q then 1 else 0)) := by
  have opposite : paritySign (g.1 + 1) = -paritySign g.1 := by
    unfold paritySign
    split <;> split <;> omega
  rw [rankEuler_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, degreeEulerTerm, opposite]
  by_cases a : g.2 = q <;> by_cases b : g.2 + shift = q <;> simp [b] <;> simp [a] <;> omega

end Jones.Khovanov.RationalFiltration
