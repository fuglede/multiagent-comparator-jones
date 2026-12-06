import Proofs.KhovanovRationalCanonicalBounds
import Proofs.KhovanovRationalRankComparison
import Proofs.KhovanovHomogeneousScalarComparison

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open RationalHomology (Complex)
open BarNatanConjugation (firstDifferential)

/-- When the unreduced rational rank reaches twice the reduced mod-two
rank, the reduced ranks over the two fields agree. -/
theorem reduced_rank_eq_modTwo_of_unreduced_max (b : Braid) (knot : IsKnot b)
    (maximal : (unreducedComplex b.word).HasRank (2 * (Reduction.homologyDegrees b).length)) :
    (reducedComplex b.word).HasRank (Reduction.homologyDegrees b).length := by
  obtain ⟨_,powers,positive,⟨comparison⟩⟩ := exists_cyclicHomologyComparison_of_knot b knot
  obtain ⟨r,u,reduced,unreduced,balance⟩ := comparison.specializationRankBalance positive
  have size := Complex.rank_eq unreduced maximal
  have upper := reduced_rank_le_modTwo b reduced
  have equal : r = (Reduction.homologyDegrees b).length := by omega
  exact equal ▸ reduced

/-- A nonzero rational class occurs in the mod-two support when the
ordinary reduced ranks over the two fields agree. -/
theorem mem_homologyDegrees_of_rational_degree (b : Braid)
    (rank : (reducedComplex b.word).HasRank (Reduction.homologyDegrees b).length) (q : Int × Int)
    (support : (reducedComplex b.word).HasNonzeroClassInDegree State.bidegree q) :
    q ∈ Reduction.homologyDegrees b := by
  obtain ⟨lifts,independent⟩ := reduced_independent_cycles_of_rank rank
  obtain ⟨cycles,_,_,span⟩ :=
    Reduction.hasRationalBasisInComputedDegrees_of_rational_rank b lifts independent (Nat.le_refl _)
  obtain ⟨z,zSupport,nonzero⟩ := support
  let t := (Reduction.braidNormalForm b).terminal
  have closed : ReducedScalars.rationalDifferential z.val = fun _ => 0 := z.property
  obtain ⟨c,w,cSupport,boundary⟩ := span q z.val closed zSupport
  apply Classical.byContradiction
  intro missing
  have cZero (i : Fin t.nodes.length) : c i = 0 := by
    apply cSupport i
    intro same
    have member : t.nodes.get i ∈ t.nodes := List.mem_iff_get.mpr ⟨i,rfl⟩
    exact missing (same ▸ List.mem_map_of_mem member)
  have comboZero : IntegralRank.rationalCombination cycles c = fun _ => 0 := by
    funext x
    unfold IntegralRank.rationalCombination
    apply RationalFiltration.sum_rat_eq_zero_of_terms
    intro i _
    rw [cZero i, Rat.zero_mul]
  apply nonzero
  apply ((reducedComplex b.word).classOf_eq_zero_iff z).mpr
  refine ⟨w, ?_⟩
  change ReducedScalars.rationalDifferential w = z.val
  rw [boundary, comboZero]
  funext x
  simp [RationalFiltration.sub, Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

/-- When the reduced ranks agree and homological degree zero has only
one quantum degree in its support, that degree determines both
canonical filtration levels. -/
theorem filtration_scalar_agreement_of_unique_degree_zero (b : Braid) (knot : IsKnot b)
    (rank : (reducedComplex b.word).HasRank (Reduction.homologyDegrees b).length) (q : Int)
    (unique : ∀ r, (0,r) ∈ Reduction.homologyDegrees b → r = q) :
    rationalCanonicalLevel b knot = q ∧
      ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  have level := unique _ (mem_homologyDegrees_of_rational_degree b rank _ (reduced_has_rationalCanonicalLevel b knot))
  obtain ⟨s,pairs,table,threshold⟩ := Reduction.homology_degree_pairing b knot
  have modTwoLevel := unique s (table.mem_iff.mpr (List.mem_cons_self (a := (0,s))))
  refine ⟨level, fun p => (threshold p).trans ?_⟩
  rw [modTwoLevel, rationalCanonicalClassAbove_iff b knot p, level]

/-- A maximal unreduced rational rank forces the first reduced mod-two
Bar–Natan differential to vanish. -/
theorem firstDifferential_eq_zero_of_unreduced_max (b : Braid)
    (maximal : (unreducedComplex b.word).HasRank (2 * (Reduction.homologyDegrees b).length))
    (h : (Reduction.ofBraid b).differential.Homology) :
    firstDifferential h = (Reduction.ofBraid b).differential.zeroClass := by
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨cycles,independent⟩ := unreduced_independent_cycles_of_rank maximal
  have deficit := Reduction.rational_rank_deficit_of_firstDifferential b h nonzero cycles independent
  omega

/-- In the narrow rank-five case, unreduced rational rank ten forces
the rational and mod-two filtration tests to agree at every cutoff. -/
theorem rank_five_width_two_filtration_scalar_agreement (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (narrow : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 2) :
    (rationalCanonicalLevel b knot = 8 ∨ rationalCanonicalLevel b knot = -8) ∧
      ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  have maximal : (unreducedComplex b.word).HasRank (2 * (Reduction.homologyDegrees b).length) := by
    rw [rank]
    exact ten
  have reduced := reduced_rank_eq_modTwo_of_unreduced_max b knot maximal
  rcases Reduction.rank_five_narrow_shape_of_first_zero b knot unit rank lo narrow
    (firstDifferential_eq_zero_of_unreduced_max b maximal) with ⟨perm,_⟩ | ⟨perm,_⟩
  · obtain ⟨level,agrees⟩ := filtration_scalar_agreement_of_unique_degree_zero b knot reduced 8
      (fun r member => by simpa [Reduction.positiveNarrowTable] using perm.mem_iff.mp member)
    exact ⟨.inl level, agrees⟩
  · obtain ⟨level,agrees⟩ := filtration_scalar_agreement_of_unique_degree_zero b knot reduced (-8)
      (fun r member => by simpa [Reduction.negativeNarrowTable] using perm.mem_iff.mp member)
    exact ⟨.inr level, agrees⟩

end Jones.Khovanov.RationalBarNatan
