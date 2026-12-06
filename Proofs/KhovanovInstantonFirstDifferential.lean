import Proofs.KhovanovBraidFilteredComparison
import Proofs.KhovanovRankFiveInstanton
import Proofs.KhovanovSmallRank
import Proofs.KhovanovPackedFirstSearch
import Proofs.KhovanovUnreducedHomogeneous

/-! The rank-five argument on the concrete braid complexes, with the
instanton and Alexander comparisons expressed as geometric inputs. -/

namespace Jones.Khovanov.SmallRank

open Reduction

/-- The reduced instanton and Alexander classification data. -/
structure ReducedInstData (b : Braid) where
  evenRank : Nat
  oddRank : Nat
  eulerAtOne : ((evenRank : Int) - oddRank).natAbs = 1
  alexanderBasis : BigradedBasis
  basisRank : alexanderBasis.length = evenRank + oddRank
  rankOneDetects : IsKnot b → evenRank + oddRank = 1 → IsUnknot b
  rankThreeTrefoil : IsKnot b → evenRank + oddRank = 3 →
    ∃ sign : Sign, MarkovEquivalent b ⟨1, List.replicate 3 ⟨0, sign⟩⟩
  rankFiveClassification : IsKnot b → evenRank + oddRank = 5 →
    rankEulerCoefficient alexanderBasis = oneCoefficient ∨ (jonesAtMinusOne b).natAbs = 5 ∨
      ∃ g outer inner center : Int,
        (outer = 1 ∨ outer = -1) ∧ (inner = 1 ∨ inner = -1) ∧ (center = 1 ∨ center = -1) ∧
        center + 2 * outer + 2 * inner = 1 ∧
          (jonesAtMinusOne b).natAbs = (fiveTermAlexanderAtMinusOne g outer inner center).natAbs

/-- The reduced geometric data together with the rational Khovanov
rank comparison in the chosen braid convention. -/
structure ReducedInstComparison (b : Braid) extends ReducedInstData b where
  reducedClasses : ∃ cycles : Fin (evenRank + oddRank) → ConcreteCube.State b.word → Rat,
    ReducedScalars.IndependentRationalCycles b.word cycles

def ReducedInstComparison.ofFiltered {b : Braid} (data : ReducedInstData b)
    (model : RationalFiltration.FilteredComparison (ReducedScalars.rationalLinear b.word)
      ReducedScalars.quantumDegree (data.evenRank + data.oddRank)) : ReducedInstComparison b :=
  ⟨data, ReducedScalars.rational_cycles_of_filtered model⟩

/-- The genus and Alexander cone data for the unreduced comparison. -/
structure UnreducedInstData (basis : BigradedBasis) where
  genus : Nat
  positiveGenus : 0 < genus
  topNonempty : 0 < quantumRank basis genus
  symmetry : quantumRank basis (-(genus : Int)) = quantumRank basis genus
  genusOneClassification : genus = 1 → quantumRank basis 1 = 2 →
    rankEulerCoefficient basis 1 = 2 ∨ rankEulerCoefficient basis 1 = -2
  coneMapRank : Nat
  rank : Nat
  firstAlexanderMaps : 0 < coneMapRank →
    ∃ q r : Int, 0 < quantumRank basis q ∧ 0 < quantumRank basis r ∧
      (r = q+1 ∨ r = q-1)
  coneBalance : rank + 2 * coneMapRank = 2 * basis.length

structure UnreducedInstComparison (b : Braid) (basis : BigradedBasis) extends UnreducedInstData basis where
  unreducedClasses : ∃ cycles : Fin rank → UnreducedCube.State b.word → Rat,
    UnreducedCube.IndependentRationalCycles b.word cycles

def UnreducedInstComparison.ofFiltered {b : Braid} {basis : BigradedBasis} (data : UnreducedInstData basis)
    (model : RationalFiltration.FilteredComparison (UnreducedCube.rationalLinear b.word)
      UnreducedCube.quantumDegree data.rank) : UnreducedInstComparison b basis :=
  ⟨data, UnreducedCube.rational_cycles_of_filtered model⟩

/-- The concrete mod-two upper bound forces the reduced instanton
rank and the reduced mod-two rank to be five. The determinant
specialization then forces the Alexander polynomial to be one. -/
theorem rank_five_of_reduced_comparison (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (data : ReducedInstComparison b) :
    data.alexanderBasis.length = 5 ∧ (homologyDegrees b).length = 5 ∧
      rankEulerCoefficient data.alexanderBasis = oneCoefficient := by
  obtain ⟨cycles, independent⟩ := data.reducedClasses
  have compare := ReducedScalars.rational_rank_le_modTwo b cycles independent
  have atMost : data.evenRank + data.oddRank ≤ 5 := Nat.le_trans compare small
  obtain ⟨rank, _, _, alexander⟩ := rank_five_case_of_instanton_classification b knot unit nontrivial
    data.evenRank data.oddRank (data.evenRank + data.oddRank) (jonesAtMinusOne b).natAbs
    data.eulerAtOne [] (by simp) atMost (rankEulerCoefficient data.alexanderBasis = oneCoefficient)
    data.rankOneDetects data.rankThreeTrefoil (fun _ => rfl) data.rankFiveClassification
  exact ⟨data.basisRank.trans rank, by omega, alexander⟩

/-- The reduced comparison already forces the full reduced rational
bidegree table to agree with its mod-two counterpart. -/
theorem reduced_bidegrees_agree_of_small_instanton_comparison (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (data : ReducedInstComparison b) :
    HasRationalBasisInComputedDegrees b := by
  obtain ⟨alexanderRank, modTwoRank, _⟩ := rank_five_of_reduced_comparison b knot unit nontrivial small data
  obtain ⟨cycles, independent⟩ := data.reducedClasses
  have rank := data.basisRank.symm.trans alexanderRank
  exact hasRationalBasisInComputedDegrees_of_rational_rank b cycles independent (by omega)

theorem ranks_of_small_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) :
    (homologyDegrees b).length = 5 ∧ reduced.evenRank + reduced.oddRank = 5 ∧
      unreduced.rank = 10 ∧ 2 ≤ unreduced.genus := by
  obtain ⟨alexanderRank, modTwoRank, alexander⟩ := rank_five_of_reduced_comparison b knot unit nontrivial small reduced
  obtain ⟨genus, ten⟩ := unreduced_instanton_rank_of_rank_five reduced.alexanderBasis unreduced.genus
    alexanderRank unreduced.positiveGenus unreduced.topNonempty unreduced.symmetry alexander
    unreduced.genusOneClassification unreduced.coneMapRank unreduced.rank unreduced.firstAlexanderMaps unreduced.coneBalance
  exact ⟨modTwoRank, reduced.basisRank.symm.trans alexanderRank, ten, genus⟩

/-- Under the rank-five comparisons both signed integral braid complexes
have boundary lattices saturated at two. -/
theorem saturated_at_two_of_small_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) :
    IntegralRank.SaturatedAtTwo (ReducedScalars.signedDifferential (word := b.word)) ∧
      IntegralRank.SaturatedAtTwo (UnreducedCube.signedDifferential (word := b.word)) := by
  obtain ⟨modTwoRank, reducedRank, unreducedRank, _⟩ :=
    ranks_of_small_instanton_comparisons b knot unit nontrivial small reduced unreduced
  obtain ⟨redCycles, redIndependent⟩ := reduced.reducedClasses
  obtain ⟨unredCycles, unredIndependent⟩ := unreduced.unreducedClasses
  exact ⟨reduced_saturated_at_two_of_rational_rank b redCycles redIndependent (by omega),
    unreduced_saturated_at_two_of_rational_rank b unredCycles unredIndependent (by omega)⟩

/-- The rank-five geometric comparisons determine the unreduced rational
bidegrees as the two shifted copies of the computed reduced table. -/
theorem unreduced_bidegrees_agree_of_small_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) :
    HasUnreducedRationalBasisInComputedDegrees b :=
  hasUnreducedRationalBasisInComputedDegrees_of_saturated b
    (saturated_at_two_of_small_instanton_comparisons b knot unit nontrivial small reduced unreduced).2

/-- Under the geometric comparisons, the first reduced differential
vanishes for a nontrivial unit-Jones knot of mod-two rank at most five. -/
theorem firstDifferential_eq_zero_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) (h : (ofBraid b).differential.Homology) :
    BarNatanConjugation.firstDifferential h = (ofBraid b).differential.zeroClass := by
  obtain ⟨modTwoRank, _, ten, _⟩ :=
    ranks_of_small_instanton_comparisons b knot unit nontrivial small reduced unreduced
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨cycles, independent⟩ := unreduced.unreducedClasses
  have deficit := rational_rank_deficit_of_firstDifferential b h nonzero cycles independent
  omega

/-- The filtered reduced and unreduced models suffice to rule out a
nonzero first differential at reduced mod-two rank five. -/
theorem firstDifferential_eq_zero_of_filtered_instanton_models (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstData b)
    (unreduced : UnreducedInstData reduced.alexanderBasis)
    (reducedModel : RationalFiltration.FilteredComparison (ReducedScalars.rationalLinear b.word)
      ReducedScalars.quantumDegree (reduced.evenRank + reduced.oddRank))
    (unreducedModel : RationalFiltration.FilteredComparison (UnreducedCube.rationalLinear b.word)
      UnreducedCube.quantumDegree unreduced.rank) (h : (ofBraid b).differential.Homology) :
    BarNatanConjugation.firstDifferential h = (ofBraid b).differential.zeroClass :=
  firstDifferential_eq_zero_of_instanton_comparisons b knot unit nontrivial small
    (ReducedInstComparison.ofFiltered reduced reducedModel) (UnreducedInstComparison.ofFiltered unreduced unreducedModel) h

theorem checkFirstDifferential_eq_false_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis)
    (degree : Int × Int) (source target : List Nat) (dual : Nat) :
    checkFirstDifferential b degree source target dual = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  obtain ⟨h, _, nonzero⟩ := checkFirstDifferential_sound b degree source target dual accepted
  exact nonzero (firstDifferential_eq_zero_of_instanton_comparisons b knot unit nontrivial small reduced unreduced h)

theorem findAnyFirstDifferential_eq_none_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) : findAnyFirstDifferential b = none :=
  (findAnyFirstDifferential_eq_none_iff b).mpr
    (firstDifferential_eq_zero_of_instanton_comparisons b knot unit nontrivial small reduced unreduced)

end Jones.Khovanov.SmallRank
