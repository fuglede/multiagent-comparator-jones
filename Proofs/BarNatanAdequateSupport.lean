import Proofs.BarNatanPairingParity

/-!
# Homological support at a one-sided adequate corner

The two-degree quantum separation from an adequate corner survives
ordinary cancellation. The canonical survivor has homological degree
zero, which restricts the side of zero on which its quantum degree lies.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube ChainBasis ResolutionComponents Adequacy

private theorem state_labelDegree_bounds {word : BraidWord n} (s : State word) :
    let free := ((componentCount (rows word s.bits) - 1 : Nat) : Int);
    -free ≤ labelDegree s.labels ∧ labelDegree s.labels ≤ free := by
  obtain ⟨projection, marked⟩ := (mem_labelings_iff _ _).mp s.valid
  have size : s.labels.length = componentCount (rows word s.bits) := by
    rw [← closedComponents_length, ← projection, List.length_map]
  have upper : s.labels.countP Prod.snd ≤ componentCount (rows word s.bits) :=
    size ▸ List.countP_le_length
  obtain ⟨block, member, contains, _⟩ := marked_vertex_unique_block (rows word s.bits)
  obtain ⟨label, hl, rfl⟩ := List.mem_map.mp (projection ▸ member)
  have lower : 0 < s.labels.countP Prod.snd :=
    List.countP_pos_iff.mpr ⟨label, hl, marked label hl contains⟩
  simp only [labelDegree_eq_of_resolution _ s.valid]
  omega

/-- Every ordinary generator at most one quantum degree above the
lower adequate bound has the homological degree of the all-zero corner. -/
theorem homology_degree_lower_of_adequate (b : Braid) (adequate : IsAdequateAt b false)
    {g : Int × Int} (member : g ∈ homologyDegrees b) :
    lowerDegree b ≤ g.2 ∧
      (g.2 < lowerDegree b + 2 → g.1 = homologicalDegree b.word 0) := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ((braidNormalForm b).path.degree_subset member)
  have ⟨lower, separated⟩ := cubeState_lower_of_adequate b adequate
    (rows_codeHeight_mem_cubeStates b.word s.bits)
  have labels := (state_labelDegree_bounds s).1
  constructor
  · change lowerDegree b ≤ quantumShift b.word s.height + labelDegree s.labels
    change lowerDegree b ≤ quantumShift b.word s.height - _ at lower
    omega
  · intro close
    change quantumShift b.word s.height + labelDegree s.labels < _ at close
    have corner : s.height = 0 := by
      by_cases boundary : s.height = 0
      · exact boundary
      have gap := separated boundary
      change lowerDegree b + 2 ≤ quantumShift b.word s.height - _ at gap
      omega
    change homologicalDegree b.word s.height = homologicalDegree b.word 0
    rw [corner]

/-- Every ordinary generator at most one quantum degree below the
upper adequate bound has the homological degree of the all-one corner. -/
theorem homology_degree_upper_of_adequate (b : Braid) (adequate : IsAdequateAt b true)
    {g : Int × Int} (member : g ∈ homologyDegrees b) :
    g.2 ≤ upperDegree b ∧
      (upperDegree b < g.2 + 2 → g.1 = homologicalDegree b.word b.word.length) := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ((braidNormalForm b).path.degree_subset member)
  have ⟨upper, separated⟩ := cubeState_upper_of_adequate b adequate
    (rows_codeHeight_mem_cubeStates b.word s.bits)
  have labels := (state_labelDegree_bounds s).2
  constructor
  · change quantumShift b.word s.height + labelDegree s.labels ≤ upperDegree b
    change quantumShift b.word s.height + _ ≤ upperDegree b at upper
    omega
  · intro close
    change upperDegree b < quantumShift b.word s.height + labelDegree s.labels + 2 at close
    have corner : s.height = b.word.length := by
      by_cases boundary : s.height = b.word.length
      · exact boundary
      have gap := separated boundary
      change quantumShift b.word s.height + _ + 2 ≤ upperDegree b at gap
      omega
    change homologicalDegree b.word s.height = homologicalDegree b.word b.word.length
    rw [corner]

/-- For a unit-Jones knot adequate at the all-zero corner, the
canonical threshold is zero with unknot closure or is at least two. -/
theorem canonical_filtration_lower_of_adequate (b : Braid) (knot : IsKnot b)
    (adequate : IsAdequateAt b false) (unit : jonesCoefficient b = oneCoefficient) :
    ∃ q, ((q = 0 ∧ IsUnknot b) ∨ 2 ≤ q) ∧
      ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
        (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q := by
  obtain ⟨q, perm, filtered⟩ := homologyDegrees_pairing_canonical b knot
  have member : (0,q) ∈ homologyDegrees b := perm.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨low, edge⟩ := homology_degree_lower_of_adequate b adequate member
  rw [lowerDegree_eq_zero_of_unit b adequate unit] at low edge
  refine ⟨q, ?_, filtered⟩
  by_cases near : q < 2
  · have even := homology_degree_quantum_even b knot member
    have count : negativeCrossings b.word = 0 := by
      have homological := edge (by simpa using near)
      unfold homologicalDegree at homological
      omega
    have none : b.word.filter (fun c => c.sign == .negative) = [] := List.length_eq_zero_iff.mp count
    have positive (c : Crossing b.gaps) (hc : c ∈ b.word) : c.sign = .positive := by
      have absent := List.filter_eq_nil_iff.mp none c hc
      cases h : c.sign <;> simp_all
    exact .inl ⟨by omega, detects_for_positive b positive knot unit⟩
  · exact .inr (by omega)

/-- For a unit-Jones knot adequate at the all-one corner, the
canonical threshold is zero with unknot closure or is at most minus two. -/
theorem canonical_filtration_upper_of_adequate (b : Braid) (knot : IsKnot b)
    (adequate : IsAdequateAt b true) (unit : jonesCoefficient b = oneCoefficient) :
    ∃ q, ((q = 0 ∧ IsUnknot b) ∨ q ≤ -2) ∧
      ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
        (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q := by
  obtain ⟨q, perm, filtered⟩ := homologyDegrees_pairing_canonical b knot
  have member : (0,q) ∈ homologyDegrees b := perm.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨high, edge⟩ := homology_degree_upper_of_adequate b adequate member
  rw [upperDegree_eq_zero_of_unit b adequate unit] at high edge
  refine ⟨q, ?_, filtered⟩
  by_cases near : -2 < q
  · have even := homology_degree_quantum_even b knot member
    have count : negativeCrossings b.word = b.word.length := by
      have homological := edge (by omega)
      unfold homologicalDegree at homological
      omega
    have negative (c : Crossing b.gaps) (hc : c ∈ b.word) : c.sign = .negative :=
      eq_of_beq (List.length_filter_eq_length_iff.mp count c hc)
    exact .inl ⟨by omega, detects_for_negative b negative knot unit⟩
  · exact .inr (by omega)

/-- One adequate corner suffices for unit-Jones detection when the
canonical class has filtration threshold zero. -/
theorem isUnknot_of_jones_unit_of_adequate_of_canonical_zero (b : Braid) (knot : IsKnot b)
    (adequate : IsAdequateAt b false ∨ IsAdequateAt b true)
    (unit : jonesCoefficient b = oneCoefficient)
    (atZero : (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 0
      (BarNatanFiltered.classOfCoefficient b true))
    (notAbove : ¬ (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 1
      (BarNatanFiltered.classOfCoefficient b true)) : IsUnknot b := by
  rcases adequate with lower | upper
  · obtain ⟨q, cases, filtered⟩ := canonical_filtration_lower_of_adequate b knot lower unit
    rcases cases with ⟨_, unknotted⟩ | positive
    · exact unknotted
    · exact (notAbove ((filtered 1).mpr (by omega))).elim
  · obtain ⟨q, cases, filtered⟩ := canonical_filtration_upper_of_adequate b knot upper unit
    rcases cases with ⟨_, unknotted⟩ | negative
    · exact unknotted
    · have nonnegative := (filtered 0).mp atZero
      omega

end Jones.Khovanov.Reduction
