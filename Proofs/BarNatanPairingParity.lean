import Proofs.BarNatanPairingEuler
import Proofs.KhovanovAdequacy

/-!
# Quantum parity of the surviving braid basis

The circle-count parity applies to every enhanced state. The certified
ordinary pivots remove degrees from the basis, so both endpoints of a
Bar–Natan pair and the remaining generator inherit that parity.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube ChainBasis ResolutionComponents

/-- Every enhanced resolution of a knot has even reduced quantum degree. -/
theorem state_quantum_even (b : Braid) (knot : IsKnot b) (s : State b.word) :
    s.bidegree.2 % 2 = 0 := by
  have parity := Adequacy.every_cubeState_quantumParity b (rows_codeHeight_mem_cubeStates b.word s.bits)
  rw [Adequacy.quantumParity_knot b knot] at parity
  have labels := labelDegree_eq_of_resolution (rows b.word s.bits) s.valid
  obtain ⟨_, member, _, _⟩ := marked_vertex_unique_block (rows b.word s.bits)
  have positive : 0 < componentCount (rows b.word s.bits) := by
    rw [← closedComponents_length]
    exact List.length_pos_of_mem member
  change (quantumShift b.word (codeHeight s.bits) + labelDegree s.labels) % 2 = 0
  rw [labels]
  omega

/-- A degree left by a pivot path was present in the input basis. -/
theorem PivotPath.degree_subset {initial terminal : FiniteComplex} (path : PivotPath initial terminal) :
    terminal.degreeTable ⊆ initial.degreeTable := by
  induction path with
  | refl _ => exact fun _ h => h
  | @step c rest e _ ih =>
    intro g hg
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp (ih hg)
    exact List.mem_map_of_mem (c.complete s.val)

theorem homology_degree_quantum_even (b : Braid) (knot : IsKnot b) {g : Int × Int}
    (hg : g ∈ homologyDegrees b) : g.2 % 2 = 0 := by
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ((braidNormalForm b).path.degree_subset hg)
  exact state_quantum_even b knot s

theorem pair_quantum_even (b : Braid) (knot : IsKnot b) {p : RisingPair}
    (hp : p ∈ (braidPairing b).pairs) : p.source.2 % 2 = 0 ∧ p.target.2 % 2 = 0 := by
  obtain ⟨survivor, perm⟩ := homologyDegrees_pairing b knot
  have both (g : Int × Int) (hg : g ∈ p.degrees) : g ∈ homologyDegrees b :=
    perm.mem_iff.mpr (List.mem_append_left [survivor] (List.mem_flatMap.mpr ⟨p,hp,hg⟩))
  exact ⟨homology_degree_quantum_even b knot (both _ (by simp [RisingPair.degrees])),
    homology_degree_quantum_even b knot (both _ (by simp [RisingPair.degrees]))⟩

theorem pair_gap_even (b : Braid) (knot : IsKnot b) {p : RisingPair}
    (hp : p ∈ (braidPairing b).pairs) : p.gap % 2 = 0 := by
  obtain ⟨source, target⟩ := pair_quantum_even b knot hp
  unfold RisingPair.gap
  omega

theorem pair_gap_ge_two (b : Braid) (knot : IsKnot b) {p : RisingPair}
    (hp : p ∈ (braidPairing b).pairs) : 2 ≤ p.gap := by
  have even := pair_gap_even b knot hp
  have rise := p.quantum
  unfold RisingPair.gap at even ⊢
  omega

/-- The canonical Bar–Natan filtration threshold of the braid is even. -/
theorem canonical_filtration_even (b : Braid) (knot : IsKnot b) :
    ∃ q : Int, q % 2 = 0 ∧ ∀ cutoff,
      (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
        (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q := by
  obtain ⟨survivor, perm, filtered⟩ := homologyDegrees_pairing_filtered b knot
  have member : survivor ∈ homologyDegrees b := perm.mem_iff.mpr (List.mem_append_right _ (by simp))
  exact ⟨survivor.2, homology_degree_quantum_even b knot member, filtered⟩

end Jones.Khovanov.Reduction
