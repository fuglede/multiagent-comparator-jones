import Proofs.KhovanovReducedScalars
import Proofs.KhovanovRankFiveInstanton
import Proofs.KhovanovSmallRank
import Proofs.KhovanovPackedFirstSearch

/-! The rank-five argument on the concrete braid complexes, with the
instanton and Alexander comparisons expressed as geometric inputs. -/

namespace Jones.Khovanov.SmallRank

open Reduction

/-- The reduced instanton classification and comparison with rational
Khovanov cochains in the chosen braid convention. -/
structure ReducedInstComparison (b : Braid) where
  evenRank : Nat
  oddRank : Nat
  eulerAtOne : ((evenRank : Int) - oddRank).natAbs = 1
  alexanderBasis : BigradedBasis
  basisRank : alexanderBasis.length = evenRank + oddRank
  reducedCycles : Fin (evenRank + oddRank) → ConcreteCube.State b.word → Rat
  reducedIndependent : ReducedScalars.IndependentRationalCycles b.word reducedCycles
  rankOneDetects : IsKnot b → evenRank + oddRank = 1 → IsUnknot b
  rankThreeTrefoil : IsKnot b → evenRank + oddRank = 3 →
    ∃ sign : Sign, MarkovEquivalent b ⟨1, List.replicate 3 ⟨0, sign⟩⟩
  rankFiveClassification : IsKnot b → evenRank + oddRank = 5 →
    rankEulerCoefficient alexanderBasis = oneCoefficient ∨ (jonesAtMinusOne b).natAbs = 5 ∨
      ∃ g outer inner center : Int,
        (outer = 1 ∨ outer = -1) ∧ (inner = 1 ∨ inner = -1) ∧ (center = 1 ∨ center = -1) ∧
        center + 2 * outer + 2 * inner = 1 ∧
        (jonesAtMinusOne b).natAbs = (fiveTermAlexanderAtMinusOne g outer inner center).natAbs

/-- The genus and Alexander cone data and the comparison with the
unreduced rational braid cube. -/
structure UnreducedInstComparison (b : Braid) (basis : BigradedBasis) where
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
  unreducedCycles : Fin rank → UnreducedCube.State b.word → Rat
  unreducedIndependent : UnreducedCube.IndependentRationalCycles b.word unreducedCycles

/-- The concrete mod-two upper bound forces the reduced instanton
rank and the reduced mod-two rank to be five. The determinant
specialization then forces the Alexander polynomial to be one. -/
theorem rank_five_of_reduced_comparison (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (data : ReducedInstComparison b) :
    data.alexanderBasis.length = 5 ∧ (homologyDegrees b).length = 5 ∧
      rankEulerCoefficient data.alexanderBasis = oneCoefficient := by
  have compare := ReducedScalars.rational_rank_le_modTwo b data.reducedCycles data.reducedIndependent
  have atMost : data.evenRank + data.oddRank ≤ 5 := Nat.le_trans compare small
  obtain ⟨rank, _, _, alexander⟩ := rank_five_case_of_instanton_classification b knot unit nontrivial
    data.evenRank data.oddRank (data.evenRank + data.oddRank) (jonesAtMinusOne b).natAbs
    data.eulerAtOne [] (by simp) atMost (rankEulerCoefficient data.alexanderBasis = oneCoefficient)
    data.rankOneDetects data.rankThreeTrefoil (fun _ => rfl) data.rankFiveClassification
  exact ⟨data.basisRank.trans rank, by omega, alexander⟩

/-- Under the geometric comparisons, the first reduced differential
vanishes for a nontrivial unit-Jones knot of mod-two rank at most five. -/
theorem firstDifferential_eq_zero_of_instanton_comparisons (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b)
    (small : (homologyDegrees b).length ≤ 5) (reduced : ReducedInstComparison b)
    (unreduced : UnreducedInstComparison b reduced.alexanderBasis) (h : (ofBraid b).differential.Homology) :
    BarNatanConjugation.firstDifferential h = (ofBraid b).differential.zeroClass := by
  obtain ⟨alexanderRank, modTwoRank, alexander⟩ := rank_five_of_reduced_comparison b knot unit nontrivial small reduced
  obtain ⟨_, ten⟩ := unreduced_instanton_rank_of_rank_five reduced.alexanderBasis unreduced.genus
    alexanderRank unreduced.positiveGenus unreduced.topNonempty unreduced.symmetry alexander
    unreduced.genusOneClassification unreduced.coneMapRank unreduced.rank unreduced.firstAlexanderMaps unreduced.coneBalance
  apply Classical.byContradiction
  intro nonzero
  have deficit := rational_rank_deficit_of_firstDifferential b h nonzero
    unreduced.unreducedCycles unreduced.unreducedIndependent
  omega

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
