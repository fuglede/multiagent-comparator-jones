import Proofs.KhovanovRationalBarNatanFreeRank
import Proofs.KhovanovRationalHomologyDimension
import Proofs.LaurentAtOne
import Proofs.KhovanovRankFiveNarrow

/-! The two rational torsion pairs in the rank-five, rank-ten case
satisfy the signed degree constraints coming from unit Jones. -/

namespace Jones.Khovanov.RationalBarNatan

open RationalHomology (Complex)
open RationalFiltration (PolynomialPivotDegrees degreeEulerTerm rankEuler_sum
  rankEuler_append degreeEulerTerm_pair)
open SparseLaurent (Polynomial coefficient weightedSum weightedSum_congr)

private def degreePolynomial (table : BigradedBasis) : Polynomial :=
  table.map (fun x => (x.2, paritySign x.1))

private theorem coefficient_degreePolynomial (table : BigradedBasis) (q : Int) :
    coefficient (degreePolynomial table) q = rankEulerCoefficient table q := by
  rw [rankEuler_sum]
  simp [coefficient, degreePolynomial, List.map_map, degreeEulerTerm, eq_comm, Function.comp_def]

private theorem weighted_degree_table_of_unit (table : BigradedBasis)
    (unit : ∀ q, rankEulerCoefficient table q = oneCoefficient q) (w : Int → Int) :
    (table.map (fun x => paritySign x.1 * w x.2)).sum = w 0 := by
  have coeff : coefficient (degreePolynomial table) = coefficient [(0,1)] := by
    funext q
    rw [coefficient_degreePolynomial, unit]
    simp [coefficient, oneCoefficient]
  have sums := weightedSum_congr coeff w
  simpa [weightedSum, degreePolynomial, List.map_map, Function.comp_def] using sums

private theorem paritySign_successor (h : Int) : paritySign (h + 1) = -paritySign h := by
  unfold paritySign
  split <;> split <;> omega

private theorem paritySign_nonzero (h : Int) : paritySign h ≠ 0 := by
  unfold paritySign
  split <;> omega

theorem table_of_two {powers : Fin 2 → Nat} (grades : PolynomialPivotDegrees 1 powers)
    {g : Int × Int} (free : grades.free = [g]) :
    grades.table = [g, grades.source 0, grades.target 0, grades.source 1, grades.target 1] := by
  unfold PolynomialPivotDegrees.table
  rw [free, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  rfl

private theorem equal_pairs_of_zero_level {powers : Fin 2 → Nat} (grades : PolynomialPivotDegrees 1 powers)
    (positive : ∀ i, 0 < powers i) (h : Int) (free : grades.free = [(h,0)]) (even : h % 2 = 0)
    (unit : ∀ q, rankEulerCoefficient grades.table q = oneCoefficient q)
    (moment : (0 : Int) = 2 * (paritySign (grades.source 0).1 * (powers 0 : Int) +
      paritySign (grades.source 1).1 * (powers 1 : Int))) :
    powers 0 = powers 1 ∧ (grades.source 0).2 = (grades.source 1).2 ∧
      paritySign (grades.source 0).1 = -paritySign (grades.source 1).1 := by
  have signs : powers 0 = powers 1 ∧ paritySign (grades.source 0).1 = -paritySign (grades.source 1).1 := by
    have := positive 0
    have := positive 1
    by_cases first : (grades.source 0).1 % 2 = 0 <;> by_cases second : (grades.source 1).1 % 2 = 0 <;>
      simp [paritySign, first, second] at moment ⊢ <;> omega
  have cancel (q : Int) :
      rankEulerCoefficient [grades.source 0, grades.target 0] q +
        rankEulerCoefficient [grades.source 1, grades.target 1] q = 0 := by
    have atQ := unit q
    rw [table_of_two grades free] at atQ
    change rankEulerCoefficient ([(h,0)] ++ ([grades.source 0, grades.target 0] ++
      [grades.source 1, grades.target 1])) q = _ at atQ
    have freeEuler : rankEulerCoefficient [(h,0)] q = oneCoefficient q := by
      rw [rankEuler_sum]
      simp [degreeEulerTerm, paritySign, even, oneCoefficient, eq_comm]
    rw [rankEuler_append, rankEuler_append, freeEuler] at atQ
    omega
  have intervals (q : Int) :
      paritySign (grades.source 0).1 *
        ((if (grades.source 0).2 = q then 1 else 0) - (if (grades.target 0).2 = q then 1 else 0)) +
      paritySign (grades.source 1).1 *
        ((if (grades.source 1).2 = q then 1 else 0) - (if (grades.target 1).2 = q then 1 else 0)) = 0 := by
    have first := degreeEulerTerm_pair (grades.source (0 : Fin 2)) (2 * (powers 0 : Int)) q
    have second := degreeEulerTerm_pair (grades.source (1 : Fin 2)) (2 * (powers 1 : Int)) q
    have atQ := cancel q
    change rankEulerCoefficient [grades.source 0, ((grades.source 0).1 + 1,
      (grades.source 0).2 + 2 * (powers 0 : Int))] q +
      rankEulerCoefficient [grades.source 1, ((grades.source 1).1 + 1,
        (grades.source 1).2 + 2 * (powers 1 : Int))] q = 0 at atQ
    rw [first,second] at atQ
    exact atQ
  have rise (i : Fin 2) : (grades.source i).2 < (grades.target i).2 := by
    unfold PolynomialPivotDegrees.target
    have := positive i
    omega
  have same : (grades.source 0).2 = (grades.source 1).2 := by
    apply Classical.byContradiction
    intro different
    have lt : (grades.source 0).2 < (grades.source 1).2 ∨ (grades.source 1).2 < (grades.source 0).2 := by omega
    rcases lt with left | right
    · have h := intervals (grades.source 0).2
      have t0 : (grades.target 0).2 ≠ (grades.source 0).2 := by have := rise 0; omega
      have t1 : (grades.target 1).2 ≠ (grades.source 0).2 := by have := rise 1; omega
      simp only [t0, Ne.symm different, t1, ite_true, ite_false, Int.sub_zero, Int.mul_one,
        Int.sub_self, Int.mul_zero, Int.add_zero] at h
      exact paritySign_nonzero _ h
    · have h := intervals (grades.source 1).2
      have t0 : (grades.target 0).2 ≠ (grades.source 1).2 := by have := rise 0; omega
      have t1 : (grades.target 1).2 ≠ (grades.source 1).2 := by have := rise 1; omega
      simp only [different, t0, t1, ite_true, ite_false, Int.sub_zero, Int.mul_one,
        Int.sub_self, Int.mul_zero, Int.zero_add] at h
      exact paritySign_nonzero _ h
  exact ⟨signs.1, same, signs.2⟩

/-- The quantum endpoint with positive Euler sign. -/
def _root_.Jones.Khovanov.RationalFiltration.PolynomialPivotDegrees.positiveEnd
    {r m : Nat} {powers : Fin m → Nat} (grades : PolynomialPivotDegrees r powers) (i : Fin m) : Int :=
  if (grades.source i).1 % 2 = 0 then (grades.source i).2 else (grades.target i).2

/-- The quantum endpoint with negative Euler sign. -/
def _root_.Jones.Khovanov.RationalFiltration.PolynomialPivotDegrees.negativeEnd
    {r m : Nat} {powers : Fin m → Nat} (grades : PolynomialPivotDegrees r powers) (i : Fin m) : Int :=
  if (grades.source i).1 % 2 = 0 then (grades.target i).2 else (grades.source i).2

private theorem pair_euler_at_ends {r m : Nat} {powers : Fin m → Nat} (grades : PolynomialPivotDegrees r powers)
    (i : Fin m) (q : Int) :
    rankEulerCoefficient [grades.source i, grades.target i] q =
      quantumIndicator q (grades.positiveEnd i) - quantumIndicator q (grades.negativeEnd i) := by
  have euler := degreeEulerTerm_pair (grades.source i) (2 * (powers i : Int)) q
  change rankEulerCoefficient [grades.source i, grades.target i] q =
    paritySign (grades.source i).1 * (quantumIndicator q (grades.source i).2 - quantumIndicator q (grades.target i).2) at euler
  rw [euler]
  by_cases even : (grades.source i).1 % 2 = 0 <;>
    simp [PolynomialPivotDegrees.positiveEnd, PolynomialPivotDegrees.negativeEnd, paritySign, even] <;> omega

private theorem quantum_path_of_nonzero_level {powers : Fin 2 → Nat} (grades : PolynomialPivotDegrees 1 powers)
    (positive : ∀ i, 0 < powers i) (h s : Int) (free : grades.free = [(h,s)]) (even : h % 2 = 0)
    (nonzero : s ≠ 0) (unit : ∀ q, rankEulerCoefficient grades.table q = oneCoefficient q) :
    (grades.positiveEnd 0 = 0 ∧ grades.negativeEnd 0 = grades.positiveEnd 1 ∧ grades.negativeEnd 1 = s) ∨
    (grades.positiveEnd 1 = 0 ∧ grades.negativeEnd 1 = grades.positiveEnd 0 ∧ grades.negativeEnd 0 = s) := by
  have distinct (i : Fin 2) : grades.positiveEnd i ≠ grades.negativeEnd i := by
    have := positive i
    by_cases evenSource : (grades.source i).1 % 2 = 0 <;>
      simp [PolynomialPivotDegrees.positiveEnd, PolynomialPivotDegrees.negativeEnd, PolynomialPivotDegrees.target,
        evenSource] <;> omega
  apply two_pair_quantum_path _ _ _ _ _ (distinct 0) (distinct 1) nonzero
  intro q
  have atQ := unit q
  rw [table_of_two grades free] at atQ
  change rankEulerCoefficient ([(h,s)] ++ ([grades.source 0, grades.target 0] ++
    [grades.source 1, grades.target 1])) q = _ at atQ
  have freeEuler : rankEulerCoefficient [(h,s)] q = quantumIndicator q s := by
    rw [rankEuler_sum]
    simp [quantumIndicator, degreeEulerTerm, paritySign, even]
  rw [rankEuler_append, rankEuler_append, freeEuler, pair_euler_at_ends grades 0, pair_euler_at_ends grades 1] at atQ
  have unitCoefficient : oneCoefficient q = quantumIndicator q 0 := by simp [oneCoefficient, quantumIndicator, eq_comm]
  rw [unitCoefficient] at atQ
  omega

/-- The two rational torsion pairs, together with the ordinary basis
and the canonical filtration level read from the same pivots. -/
theorem rank_five_rational_pivot_degrees_with_filtration (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) :
    let s := rationalCanonicalLevel b knot
    ∃ (powers : Fin 2 → Nat) (grades : PolynomialPivotDegrees 1 powers),
      Nonempty (CyclicHomologyComparison b.word powers) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word) ConcreteCube.State.bidegree grades.table) ∧
      (∀ i, 2 ≤ powers i) ∧
      grades.free = [(0,s)] ∧
      (∀ q, rankEulerCoefficient grades.table q = oneCoefficient q) ∧
      s = 2 * (paritySign (grades.source 0).1 * (powers 0 : Int) +
        paritySign (grades.source 1).1 * (powers 1 : Int)) ∧
      (s = 0 → powers 0 = powers 1 ∧ (grades.source 0).2 = (grades.source 1).2 ∧
        paritySign (grades.source 0).1 = -paritySign (grades.source 1).1) ∧
      (s ≠ 0 →
        (grades.positiveEnd 0 = 0 ∧ grades.negativeEnd 0 = grades.positiveEnd 1 ∧ grades.negativeEnd 1 = s) ∨
        (grades.positiveEnd 1 = 0 ∧ grades.negativeEnd 1 = grades.positiveEnd 0 ∧ grades.negativeEnd 0 = s)) := by
  obtain ⟨m,powers,grades,euler,basis,⟨s,free,threshold⟩,positive,⟨comparison⟩⟩ :=
    exists_cyclicHomologyComparison_with_filtration b knot
  dsimp only
  rw [rationalCanonicalLevel_eq_of_threshold b knot s threshold]
  have reducedEq := Complex.rank_eq (comparison.reducedCoordinates_of_positive positive) reducedRank
  have two : m = 2 := by omega
  subst m
  have unreducedEq := Complex.rank_eq comparison.unreducedCoordinates unreducedRank
  have balance := TangleModule.coneRank_two_balance positive
  rw [unreducedEq, TangleModule.coneRank_one positive, reducedEq] at balance
  have noFirstOrder : (List.ofFn powers).count 1 = 0 := by omega
  have enough (i : Fin 2) : 2 ≤ powers i := by
    have notOne : powers i ≠ 1 :=
      fun equal => (List.count_eq_zero.mp noFirstOrder) (List.mem_ofFn.mpr ⟨i,equal⟩)
    have := positive i
    omega
  have unitEuler (q : Int) : rankEulerCoefficient grades.table q = oneCoefficient q :=
    (euler q).trans (congrFun ((jonesCoefficient_eq_one_iff b).mp unit) q)
  have moment := weighted_degree_table_of_unit grades.table unitEuler id
  rw [table_of_two grades free] at moment
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero, id,
    PolynomialPivotDegrees.target, paritySign_successor] at moment
  have evenSign : paritySign 0 = 1 := by simp [paritySign]
  rw [evenSign, Int.one_mul] at moment
  have sEq : s = 2 * (paritySign (grades.source 0).1 * (powers 0 : Int) +
      paritySign (grades.source 1).1 * (powers 1 : Int)) := by
    by_cases first : (grades.source 0).1 % 2 = 0 <;> by_cases second : (grades.source 1).1 % 2 = 0 <;>
      simp [paritySign, first, second] at moment ⊢ <;> omega
  refine ⟨powers,grades,⟨comparison⟩,basis,enough,free,unitEuler,sEq,?_,?_⟩
  · intro zero
    rw [zero] at free sEq
    exact equal_pairs_of_zero_level grades positive 0 free rfl unitEuler sEq
  · intro nonzero
    exact quantum_path_of_nonzero_level grades positive 0 s free rfl nonzero unitEuler

/-- The rational rank-five pivot constraints with their homogeneous
basis of ordinary reduced homology. -/
theorem rank_five_rational_pivot_degrees_with_basis (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) :
    ∃ (powers : Fin 2 → Nat) (grades : PolynomialPivotDegrees 1 powers) (h s : Int),
      Nonempty (CyclicHomologyComparison b.word powers) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word) ConcreteCube.State.bidegree grades.table) ∧
      (∀ i, 2 ≤ powers i) ∧
      grades.free = [(h,s)] ∧ h = 0 ∧
      (∀ q, rankEulerCoefficient grades.table q = oneCoefficient q) ∧
      s = 2 * (paritySign (grades.source 0).1 * (powers 0 : Int) +
        paritySign (grades.source 1).1 * (powers 1 : Int)) ∧
      (s = 0 → powers 0 = powers 1 ∧ (grades.source 0).2 = (grades.source 1).2 ∧
        paritySign (grades.source 0).1 = -paritySign (grades.source 1).1) ∧
      (s ≠ 0 →
        (grades.positiveEnd 0 = 0 ∧ grades.negativeEnd 0 = grades.positiveEnd 1 ∧ grades.negativeEnd 1 = s) ∨
        (grades.positiveEnd 1 = 0 ∧ grades.negativeEnd 1 = grades.positiveEnd 0 ∧ grades.negativeEnd 0 = s)) := by
  obtain ⟨powers,grades,comparison,basis,enough,free,euler,moment,zeroLevel,path⟩ :=
    rank_five_rational_pivot_degrees_with_filtration b knot unit reducedRank unreducedRank
  exact ⟨powers,grades,0,rationalCanonicalLevel b knot,comparison,basis,enough,free,rfl,euler,moment,zeroLevel,path⟩

/-- At reduced rational rank five and unreduced rational rank ten,
unit Jones constrains the degrees and orders of the two torsion pairs.
If the free generator has quantum degree zero, the pairs have the
same quantum endpoints and opposite homological parity. -/
theorem rank_five_rational_pivot_degrees (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) :
    ∃ (powers : Fin 2 → Nat) (grades : PolynomialPivotDegrees 1 powers) (h s : Int),
      Nonempty (CyclicHomologyComparison b.word powers) ∧ (∀ i, 2 ≤ powers i) ∧
      grades.free = [(h,s)] ∧ h % 2 = 0 ∧
      (∀ q, rankEulerCoefficient grades.table q = oneCoefficient q) ∧
      s = 2 * (paritySign (grades.source 0).1 * (powers 0 : Int) +
        paritySign (grades.source 1).1 * (powers 1 : Int)) ∧
      (s = 0 → powers 0 = powers 1 ∧ (grades.source 0).2 = (grades.source 1).2 ∧
        paritySign (grades.source 0).1 = -paritySign (grades.source 1).1) ∧
      (s ≠ 0 →
        (grades.positiveEnd 0 = 0 ∧ grades.negativeEnd 0 = grades.positiveEnd 1 ∧ grades.negativeEnd 1 = s) ∨
        (grades.positiveEnd 1 = 0 ∧ grades.negativeEnd 1 = grades.positiveEnd 0 ∧ grades.negativeEnd 0 = s)) := by
  obtain ⟨powers,grades,h,s,comparison,_,enough,free,rfl,euler,moment,zeroLevel,path⟩ :=
    rank_five_rational_pivot_degrees_with_basis b knot unit reducedRank unreducedRank
  exact ⟨powers,grades,0,s,comparison,enough,free,rfl,euler,moment,zeroLevel,path⟩

/-- At rational rank five and unreduced rank ten, two neighboring
ordinary rational diagonals force the narrow homogeneous tables
and two exponent-two pairs for a unit-Jones knot. -/
theorem rank_five_rational_width_two (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (narrow : ∀ q, (reducedComplex b.word).HasNonzeroClassInDegree ConcreteCube.State.bidegree q →
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 2) :
    ∃ (powers : Fin 2 → Nat) (grades : PolynomialPivotDegrees 1 powers) (s : Int),
      Nonempty (CyclicHomologyComparison b.word powers) ∧ (∀ i, powers i = 2) ∧ grades.free = [(0,s)] ∧
      ((s = 8 ∧ Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word)
        ConcreteCube.State.bidegree Reduction.positiveNarrowTable)) ∨
      (s = -8 ∧ Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word)
        ConcreteCube.State.bidegree Reduction.negativeNarrowTable))) := by
  obtain ⟨powers,grades,_,s,comparison,⟨basis⟩,enough,free,rfl,_,_,zeroLevel,path⟩ :=
    rank_five_rational_pivot_degrees_with_basis b knot unit reducedRank unreducedRank
  have within (q : Int × Int) (member : q ∈ grades.table) :
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 2 :=
    narrow q ((basis.mem_table_iff q).mp member)
  have bothEnds (i : Fin 2) : grades.source i ∈ grades.table ∧ grades.target i ∈ grades.table := by
    rw [table_of_two grades free]
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have eq : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      simp
  have bounds (i : Fin 2) : powers i = 2 ∧ (grades.source i).2 - 2 * (grades.source i).1 = lo := by
    have low := (within _ (bothEnds i).1).1
    have high := (within _ (bothEnds i).2).2
    have minimum := enough i
    change (grades.source i).2 + 2 * (powers i : Int) - 2 * ((grades.source i).1 + 1) ≤ lo + 2 at high
    omega
  have nonzero : s ≠ 0 := by
    intro eq
    obtain ⟨_,quantum,signs⟩ := zeroLevel eq
    have hEq : (grades.source 0).1 = (grades.source 1).1 := by
      have first := (bounds 0).2
      have second := (bounds 1).2
      omega
    rw [hEq] at signs
    exact paritySign_nonzero (grades.source 1).1 (by omega)
  let pair (i : Fin 2) : Pivot.QuantumPair :=
    ⟨grades.source i, grades.target i, rfl, by
      change (grades.source i).2 + 2 ≤ (grades.source i).2 + 2 * (powers i : Int)
      have := enough i
      omega⟩
  have rise (i : Fin 2) : (pair i).target.2 = (pair i).source.2 + 4 := by
    change (grades.source i).2 + 2 * (powers i : Int) = (grades.source i).2 + 4
    rw [(bounds i).1]
    omega
  have freeWithin : lo ≤ s ∧ s ≤ lo + 2 := by
    have inTable : ((0 : Int),s) ∈ grades.table := by rw [table_of_two grades free]; simp
    simpa using within (0,s) inTable
  have shape (i j : Fin 2) (start : Reduction.edgeStart (pair i) = 0)
      (join : Reduction.edgeEnd (pair i) = Reduction.edgeStart (pair j)) (finish : Reduction.edgeEnd (pair j) = s) :
      (s = 8 ∧ [(0,s),(pair i).source,(pair i).target,(pair j).source,(pair j).target].Perm Reduction.positiveNarrowTable) ∨
      (s = -8 ∧ [(0,s),(pair i).source,(pair i).target,(pair j).source,(pair j).target].Perm Reduction.negativeNarrowTable) :=
    Reduction.directed_pairs_shape s lo (pair i) (pair j) (bounds i).2 (bounds j).2 (rise i) (rise j)
      freeWithin nonzero start join finish
  have tableShape : (s = 8 ∧ grades.table.Perm Reduction.positiveNarrowTable) ∨
      (s = -8 ∧ grades.table.Perm Reduction.negativeNarrowTable) := by
    have perm : grades.table.Perm [(0,s),(pair 1).source,(pair 1).target,(pair 0).source,(pair 0).target] := by
      rw [table_of_two grades free]
      exact (List.perm_append_comm (l₁ := [grades.source 0, grades.target 0])
        (l₂ := [grades.source 1, grades.target 1])).cons (0,s)
    rcases path nonzero with ⟨start,join,finish⟩ | ⟨start,join,finish⟩
    · simpa only [table_of_two grades free] using shape 0 1 start join finish
    · rcases shape 1 0 start join finish with ⟨q,h⟩ | ⟨q,h⟩
      · exact .inl ⟨q, perm.trans h⟩
      · exact .inr ⟨q, perm.trans h⟩
  refine ⟨powers,grades,s,comparison,fun i => (bounds i).1,free,?_⟩
  rcases tableShape with ⟨q,h⟩ | ⟨q,h⟩
  · exact .inl ⟨q,⟨basis.permuteTable h⟩⟩
  · exact .inr ⟨q,⟨basis.permuteTable h⟩⟩

/-- In the narrow rank-five case the filtration of the specialized
rational class distinguishes the two ordinary degree tables. -/
theorem rank_five_rational_width_two_filtration (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (narrow : ∀ q, (reducedComplex b.word).HasNonzeroClassInDegree ConcreteCube.State.bidegree q →
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 2) :
    (Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word)
        ConcreteCube.State.bidegree Reduction.positiveNarrowTable) ∧ rationalCanonicalLevel b knot = 8) ∨
    (Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word)
        ConcreteCube.State.bidegree Reduction.negativeNarrowTable) ∧ rationalCanonicalLevel b knot = -8) := by
  obtain ⟨_,_,_,_,_,_,shape⟩ := rank_five_rational_width_two b knot unit reducedRank unreducedRank lo narrow
  have support := reduced_has_rationalCanonicalLevel b knot
  rcases shape with ⟨_,⟨basis⟩⟩ | ⟨_,⟨basis⟩⟩
  · refine .inl ⟨⟨basis⟩,?_⟩
    have member := (basis.mem_table_iff _).mpr support
    simpa [Reduction.positiveNarrowTable] using member
  · refine .inr ⟨⟨basis⟩,?_⟩
    have member := (basis.mem_table_iff _).mpr support
    simpa [Reduction.negativeNarrowTable] using member

/-- A degree-zero resolution must have a reduced state in quantum
degree eight or minus eight in the narrow rank-five case. -/
theorem rank_five_rational_width_two_requires_state (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (narrow : ∀ q, (reducedComplex b.word).HasNonzeroClassInDegree ConcreteCube.State.bidegree q →
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 2) :
    ∃ t : ConcreteCube.State b.word, t.bidegree = (0,8) ∨ t.bidegree = (0,-8) := by
  obtain ⟨t,degree⟩ := exists_state_at_rationalCanonicalLevel b knot
  rcases rank_five_rational_width_two_filtration b knot unit reducedRank unreducedRank lo narrow with
    ⟨_,positive⟩ | ⟨_,negative⟩
  · exact ⟨t,.inl (positive ▸ degree)⟩
  · exact ⟨t,.inr (negative ▸ degree)⟩


end Jones.Khovanov.RationalBarNatan
