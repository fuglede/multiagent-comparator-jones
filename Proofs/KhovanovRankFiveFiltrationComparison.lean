import Proofs.KhovanovRationalCanonicalBounds
import Proofs.KhovanovRationalRankComparison
import Proofs.KhovanovHomogeneousScalarComparison
import Proofs.KhovanovRankFiveRationalWidthFour
import Proofs.KhovanovRankFiveAcyclicCuts
import Proofs.KhovanovRationalFiltrationScalarComparison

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

private theorem perm_of_nodup_subset_of_length {α : Type} [DecidableEq α]
    (l r : List α) (nd : l.Nodup) (subset : l ⊆ r) (length : l.length = r.length) : l.Perm r := by
  induction l generalizing r with
  | nil => exact List.Perm.of_eq (List.eq_nil_of_length_eq_zero length.symm).symm
  | cons a tail ih =>
    obtain ⟨away,tailNodup⟩ := List.nodup_cons.mp nd
    have present : a ∈ r := subset List.mem_cons_self
    have remainder := List.perm_cons_erase present
    have lengthEq : tail.length = (r.erase a).length := by
      have eq := length.trans remainder.length_eq
      simpa only [List.length_cons, Nat.succ_inj] using eq
    have tailSubset : tail ⊆ r.erase a := by
      intro x hx
      have different : x ≠ a := fun eq => away (eq ▸ hx)
      exact (List.mem_erase_of_ne different).mpr (subset (List.mem_cons_of_mem _ hx))
    exact ((ih _ tailNodup tailSubset lengthEq).cons a).trans remainder.symm

/-- At mod-two reduced rank five and rational unreduced rank ten,
the two canonical levels in diagonal width four agree unless the
ordinary table is one of two specified tables. In those tables the
only possible disagreement is between zero and the indicated ±2. -/
theorem rank_five_width_four_filtration_scalar_comparison (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4) :
    let s := rationalCanonicalLevel b knot
    ∃ r : Int, (∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ r) ∧
      (s = r ∨
        ((Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable ∧
          ((s = 0 ∧ r = 2) ∨ (s = 2 ∧ r = 0))) ∨
        ((Reduction.homologyDegrees b).Perm Reduction.negativeAmbiguousWidthFourTable ∧
          ((s = 0 ∧ r = -2) ∨ (s = -2 ∧ r = 0)))) := by
  let s := rationalCanonicalLevel b knot
  have maximal : (unreducedComplex b.word).HasRank (2 * (Reduction.homologyDegrees b).length) := by
    rw [rank]
    exact ten
  have reduced := reduced_rank_eq_modTwo_of_unreduced_max b knot maximal
  have reducedFive : (reducedComplex b.word).HasRank 5 := rank ▸ reduced
  have support (q : Int × Int) (hq : (reducedComplex b.word).HasNonzeroClassInDegree State.bidegree q) :
      q ∈ Reduction.homologyDegrees b := mem_homologyDegrees_of_rational_degree b reduced q hq
  obtain ⟨_,grades,_,⟨basis⟩,_,shape⟩ :=
    rank_five_rational_width_four b knot unit reducedFive ten lo (fun q hq => bounds q (support q hq))
  obtain ⟨r,threshold,binaryMember,binary⟩ := Reduction.rank_five_width_four_modTwo_tables b knot unit rank lo bounds
    (firstDifferential_eq_zero_of_unreduced_max b maximal)
  refine ⟨r,threshold,?_⟩
  rcases shape with ⟨zero,_,_,_,_⟩ | ⟨⟨tab,entry,perm⟩,_⟩
  · rcases binary with rZero | ⟨tab,rEntry,rPerm⟩
    · exact .inl (zero.trans rZero.symm)
    · have zeroDegree : (0,0) ∈ Reduction.homologyDegrees b := by
        have mem := support _ (reduced_has_rationalCanonicalLevel b knot)
        simpa only [zero] using mem
      rcases Reduction.widthFourPathTables_of_mem_zero _ rEntry (rPerm.mem_iff.mp zeroDegree) with
        ⟨positive,eq⟩ | ⟨negative,eq⟩
      · exact .inr (.inl ⟨eq ▸ rPerm,.inl ⟨zero,positive⟩⟩)
      · exact .inr (.inr ⟨eq ▸ rPerm,.inl ⟨zero,negative⟩⟩)
  · have subset : tab ⊆ Reduction.homologyDegrees b := fun q hq =>
      support q ((basis.mem_table_iff q).mp (perm.mem_iff.mpr hq))
    rcases binary with rZero | ⟨other,rEntry,rPerm⟩
    · have degreeTable : (Reduction.homologyDegrees b).Perm tab :=
        (perm_of_nodup_subset_of_length tab _ (Reduction.widthFourPathTables_nodup _ entry) subset
          ((Reduction.widthFourPathTables_length _ entry).trans rank.symm)).symm
      have zeroDegree : (0,0) ∈ Reduction.homologyDegrees b := by
        simpa only [rZero] using binaryMember
      rcases Reduction.widthFourPathTables_of_mem_zero _ entry (degreeTable.mem_iff.mp zeroDegree) with
        ⟨positive,eq⟩ | ⟨negative,eq⟩
      · exact .inr (.inl ⟨eq ▸ degreeTable,.inr ⟨positive,rZero⟩⟩)
      · exact .inr (.inr ⟨eq ▸ degreeTable,.inr ⟨negative,rZero⟩⟩)
    · exact .inl (Reduction.widthFourPathTables_level_of_subset _ entry _ rEntry
        (fun q hq => rPerm.mem_iff.mp (subset hq)))

/-- The two filtrations agree if the writhe interval cannot contain
zero together with either of the possible exceptional levels ±2. -/
theorem rank_five_width_four_filtration_scalar_agreement_of_writhe (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (separates : writhe b.word - b.gaps ≤ 0 ∧ 0 ≤ writhe b.word + b.gaps →
      -2 < writhe b.word - b.gaps ∧ writhe b.word + b.gaps < 2) :
    ∀ p, Reduction.canonicalClassAbove b p ↔ rationalCanonicalClassAbove b p := by
  obtain ⟨r,threshold,shape⟩ := rank_five_width_four_filtration_scalar_comparison b knot unit rank ten lo bounds
  obtain ⟨rationalLow,rationalHigh⟩ := rationalCanonicalLevel_writhe_bounds b knot
  have binaryLow := (threshold _).mp (Reduction.canonical_above_writhe_sub_gaps b knot)
  have binaryHigh := Reduction.canonical_classAbove_le_writhe_add_gaps b ((threshold r).mpr (Int.le_refl _))
  have equal : rationalCanonicalLevel b knot = r := by
    rcases shape with eq | ⟨_,pos⟩ | ⟨_,neg⟩
    · exact eq
    · have interval := separates (by omega)
      omega
    · have interval := separates (by omega)
      omega
  intro p
  rw [threshold, rationalCanonicalClassAbove_iff b knot, equal]

/-- In the narrow rank-five case of width four, a discrepancy can
only have rational level zero and mod-two level ±2 on the corresponding
exceptional table. A zero mod-two level forces agreement. -/
theorem rank_five_width_four_filtration_agreement_or_rational_zero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4) :
    let s := rationalCanonicalLevel b knot
    ∃ r : Int, (∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ r) ∧
      (s = r ∨ (s = 0 ∧
        ((r = 2 ∧ (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable) ∨
         (r = -2 ∧ (Reduction.homologyDegrees b).Perm Reduction.negativeAmbiguousWidthFourTable)))) := by
  obtain ⟨r,threshold,shape⟩ := rank_five_width_four_filtration_scalar_comparison b knot unit rank ten lo bounds
  refine ⟨r,threshold,?_⟩
  rcases shape with same | ⟨table,positive⟩ | ⟨table,negative⟩
  · exact .inl same
  · rcases positive with ⟨rationalZero,binaryTwo⟩ | ⟨rationalTwo,binaryZero⟩
    · exact .inr ⟨rationalZero,.inl ⟨binaryTwo,table⟩⟩
    · have nodup := table.nodup_iff.mpr (by decide +kernel : Reduction.positiveAmbiguousWidthFourTable.Nodup)
      have binaryAbove := (Reduction.rank_five_acyclic_cuts_of_zero_level b knot rank nodup
        (fun p => binaryZero ▸ threshold p)).1 2 (by decide) (by
        intro g member nonfree
        have inTable := table.mem_iff.mp member
        change g ∈ [(0,2),(0,0),(1,6),(1,2),(2,6)] at inTable
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inTable
        rcases inTable with rfl | rfl | rfl | rfl | rfl
        · decide
        · exact (nonfree rfl).elim
        · decide
        · decide
        · decide)
      have rationalAbove := (rationalCanonicalClassAbove_iff b knot 2).mpr
        (by rw [show rationalCanonicalLevel b knot = 2 from rationalTwo]; exact Int.le_refl _)
      exact (not_rationalClassAbove_of_acyclicAbove_modTwo b knot 2 binaryAbove rationalAbove).elim
  · rcases negative with ⟨rationalZero,binaryNegTwo⟩ | ⟨rationalNegTwo,binaryZero⟩
    · exact .inr ⟨rationalZero,.inr ⟨binaryNegTwo,table⟩⟩
    · have nodup := table.nodup_iff.mpr (by decide +kernel : Reduction.negativeAmbiguousWidthFourTable.Nodup)
      have binaryBelow := (Reduction.rank_five_acyclic_cuts_of_zero_level b knot rank nodup
        (fun p => binaryZero ▸ threshold p)).2 0 (Int.le_refl _) (by
        intro g member nonfree
        have inTable := table.mem_iff.mp member
        change g ∈ [(0,-2),(-1,-6),(0,0),(-2,-6),(-1,-2)] at inTable
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inTable
        rcases inTable with rfl | rfl | rfl | rfl | rfl
        · decide
        · decide
        · exact (nonfree rfl).elim
        · decide
        · decide)
      have rationalAbove := (rationalCanonicalClassAbove_iff b knot 0).mp
        (rationalClassAbove_of_acyclicBelow_modTwo b knot 0 binaryBelow)
      rw [show rationalCanonicalLevel b knot = -2 from rationalNegTwo] at rationalAbove
      omega

/-- The remaining width-four discrepancies force order-two homology
in a specified integral Bar–Natan filtration cut. -/
theorem rank_five_width_four_filtration_agreement_or_order_two (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4) :
    let s := rationalCanonicalLevel b knot
    ∃ r : Int, (∀ p, Reduction.canonicalClassAbove b p ↔ p ≤ r) ∧
      (s = r ∨ (s = 0 ∧
        ((r = 2 ∧ (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable ∧ UpperCutOrderTwo b 2) ∨
         (r = -2 ∧ (Reduction.homologyDegrees b).Perm Reduction.negativeAmbiguousWidthFourTable ∧ LowerCanonicalCutOrderTwo b 0)))) := by
  obtain ⟨r,threshold,shape⟩ :=
    rank_five_width_four_filtration_agreement_or_rational_zero b knot unit rank ten lo bounds
  refine ⟨r,threshold,?_⟩
  rcases shape with same | ⟨zero,⟨positive,table⟩ | ⟨negative,table⟩⟩
  · exact .inl same
  · refine .inr ⟨zero,.inl ⟨positive,table,?_⟩⟩
    apply upper_order_two_of_modTwo_above_rational b knot 2
    · exact (threshold 2).mpr (by omega)
    · intro high
      have impossible := (rationalCanonicalClassAbove_iff b knot 2).mp high
      rw [show rationalCanonicalLevel b knot = 0 from zero] at impossible
      omega
  · refine .inr ⟨zero,.inr ⟨negative,table,?_⟩⟩
    apply lower_order_two_of_rational_above_modTwo b knot 0
    · exact (rationalCanonicalClassAbove_iff b knot 0).mpr (by rw [show rationalCanonicalLevel b knot = 0 from zero]; decide)
    · intro high
      have impossible := (threshold 0).mp high
      omega

/-- The two exceptional tables require saturation checks at just one
cut each to establish scalar agreement throughout width four. -/
theorem rank_five_width_four_filtration_agreement_of_cut_saturation (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (Reduction.homologyDegrees b).length = 5)
    (ten : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (bounds : ∀ g ∈ Reduction.homologyDegrees b, lo ≤ g.2 - 2 * g.1 ∧ g.2 - 2 * g.1 ≤ lo + 4)
    (upper : (Reduction.homologyDegrees b).Perm Reduction.positiveAmbiguousWidthFourTable →
      upperBoundariesSaturatedAtTwo b.word 2)
    (lower : (Reduction.homologyDegrees b).Perm Reduction.negativeAmbiguousWidthFourTable →
      lowerBoundariesSaturatedAtTwo b.word 0) :
    ∀ q, Reduction.canonicalClassAbove b q ↔ rationalCanonicalClassAbove b q := by
  obtain ⟨r,threshold,shape⟩ :=
    rank_five_width_four_filtration_agreement_or_order_two b knot unit rank ten lo bounds
  have same : rationalCanonicalLevel b knot = r := by
    rcases shape with same | ⟨_,⟨_,table,torsion⟩ | ⟨_,table,torsion⟩⟩
    · exact same
    · obtain ⟨u,v,_,vHigh,_,_,_,_,twice,nonboundary,_⟩ := torsion
      obtain ⟨w,wHigh,hw⟩ := upper table u v vHigh twice
      exact (nonboundary w wHigh hw).elim
    · obtain ⟨_,u,v,_,_,_,_,twice,nonboundary⟩ := torsion
      obtain ⟨w,hw⟩ := lower table u v twice
      exact (nonboundary w hw).elim
  intro q
  rw [threshold, rationalCanonicalClassAbove_iff b knot, same]

end Jones.Khovanov.RationalBarNatan
