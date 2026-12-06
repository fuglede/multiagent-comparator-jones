import Proofs.KhovanovUnreducedCommutator
import Proofs.KhovanovUnreducedExactSequence
import Proofs.KhovanovPackedRankCertificate

/-! Marked-circle raising splits the reduced inclusion and transfers
the Bockstein implication to the packed first differential. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph ConcreteCube ResolutionComponents ChainBasis SaddleEnumeration
open Pivot Linearization

variable {n : Nat} {word : BraidWord n}

private theorem lowered_mark_iff (s : ConcreteCube.State word) (c : List Vertex)
    (hc : c ∈ closedComponents (rows word s.bits)) (marked : mark ∈ c) (x : Vertex) :
    sameCircle (rows word s.bits) mark x = true ↔ x ∈ c :=
  (sameCircle_iff_connected _ (by simp [mem_closedVertices, mark])).trans
    (mem_component_iff_connected hc marked).symm

private theorem marked_raising_exists (s t : ConcreteCube.State word) :
    (∃ c, c ∈ raisingCircles (s, true) (t, false)) ↔ s = t := by
  constructor
  · rintro ⟨c, raising⟩
    obtain ⟨bits, hc, _, off⟩ := (mem_raisingCircles_iff_labels (s, true) (t, false) c).mp raising
    have marked : mark ∈ c := Classical.byContradiction (fun h => by
      have same := off mark h
      rw [color_mark, color_mark] at same
      exact Bool.false_ne_true same.symm)
    apply ConcreteCube.State.ext_by_bits_color bits
    funext x
    by_cases inside : x ∈ c
    · have oldPath := (mem_component_iff_connected hc marked).mp inside
      have newPath : Connected (closedEdges (rows word t.bits)) mark x := by rw [← bits]; exact oldPath
      exact (s.colored oldPath).symm.trans (s.marked.trans (t.marked.symm.trans (t.colored newPath)))
    · have same := off x inside
      rw [color_marked] at same
      change s.color x = (if sameCircle (rows word t.bits) mark x then false else t.color x) at same
      have test : sameCircle (rows word t.bits) mark x ≠ true := by
        rw [← bits]
        exact fun h => inside ((lowered_mark_iff s c hc marked x).mp h)
      rwa [ite_eq_right test] at same
  · rintro rfl
    obtain ⟨c, hc, marked, _⟩ := closedComponents_unique_block (rows word s.bits) (x := mark)
      (by simp [mem_closedVertices, mark])
    refine ⟨c, (mem_raisingCircles_iff_labels (s, true) (s, false) c).mpr
      ⟨rfl, hc, fun x inside => ⟨?_, ?_⟩, fun x outside => ?_⟩⟩
    · rw [color_marked]
      exact (s.colored ((mem_component_iff_connected hc marked).mp inside)).symm.trans s.marked
    · change (if sameCircle (rows word s.bits) mark x then false else s.color x) = false
      rw [ite_eq_left ((lowered_mark_iff s c hc marked x).mpr inside)]
    · rw [color_marked]
      change s.color x = (if sameCircle (rows word s.bits) mark x then false else s.color x)
      rw [ite_eq_right (fun h => outside ((lowered_mark_iff s c hc marked x).mp h))]

private theorem marked_raising_coefficient (s t : ConcreteCube.State word) :
    (!(raisingCircles (s, true) (t, false)).isEmpty) = (t == s) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true', beq_iff_eq, eq_comm (a := t) (b := s)]
  cases h : raisingCircles (s, true) (t, false) with
  | nil => simpa [h] using marked_raising_exists s t
  | cons c tail =>
    exact ⟨fun _ => (marked_raising_exists s t).mp ⟨c, by simp [h]⟩, fun _ => rfl⟩

/-- There is exactly one marked-circle raise between the two copies of
the same reduced state. -/
theorem marked_raising_count (s t : ConcreteCube.State word) :
    (raisingCircles (s, true) (t, false)).length = if s = t then 1 else 0 := by
  have atMostOne := raisingCircles_length_le_one (s, true) (t, false)
  by_cases equal : s = t
  · rw [ite_eq_left equal]
    obtain ⟨c, hc⟩ := (marked_raising_exists s t).mpr equal
    have positive := List.length_pos_of_mem hc
    omega
  · rw [ite_eq_right equal]
    by_cases empty : raisingCircles (s, true) (t, false) = []
    · rw [empty]
      rfl
    · obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ empty
      exact (equal ((marked_raising_exists s t).mp ⟨c, hc⟩)).elim

/-- Read the marked-1 component after raising a marked-X vector.
Only the raise of the marked circle contributes to that component. -/
theorem quotient_raise_include (v : Vector (ConcreteCube.State word)) :
    quotientVector (raiseLabels (includeVector v)) = v := by
  funext t
  change sum ((ConcreteCube.states word).flatMap fun s => [(s, false), (s, true)])
    (fun s => includeVector v s && !(raisingCircles s (t, false)).isEmpty) = v t
  rw [sum_flatMap]
  simp only [sum_cons, sum_nil, includeVector, Bool.false_and, Bool.true_and,
    Bool.false_xor, Bool.xor_false, marked_raising_coefficient]
  simpa only [Bool.and_comm] using
    sum_delta (ConcreteCube.states word) (ConcreteCube.states_nodup word) t (ConcreteCube.mem_states t) v

theorem raiseLabels_chain (v : Vector (State word)) :
    (complex word).d (raiseLabels v) = raiseLabels ((complex word).d v) :=
  raise_chain_of_commutator integralRaise signedCorrection raiseLabels integral_raise_commutator modTwo_integralRaise v

/-- The marked-X inclusion splits on ordinary mod-two homology. -/
theorem includeHomology_injective : Function.Injective (includeHomology word) := by
  intro u v
  refine Quotient.inductionOn₂ u v ?_
  intro a b equal
  obtain ⟨w, boundary⟩ := Quotient.exact equal
  change (complex word).d w = add (includeVector a.val) (includeVector b.val) at boundary
  apply Quotient.sound
  refine ⟨quotientVector (raiseLabels w), ?_⟩
  change (LinearizedCube.complex word).d (quotientVector (raiseLabels w)) = add a.val b.val
  rw [← quotient_chain, raiseLabels_chain, boundary, raiseLabels_add]
  funext s
  have aSplit := congrFun (quotient_raise_include a.val) s
  have bSplit := congrFun (quotient_raise_include b.val) s
  change ((quotientVector (raiseLabels (includeVector a.val))) s ^^
    (quotientVector (raiseLabels (includeVector b.val))) s) = (a.val s ^^ b.val s)
  rw [aSplit, bSplit]

theorem raiseOnHomology_zero : raiseOnHomology word (complex word).zeroClass = (complex word).zeroClass := by
  have h := raiseLabels_add (zero : Vector (State word)) zero
  rw [add_self, add_self] at h
  exact congrArg (Quotient.mk _) (Subtype.ext h)

/-- The unreduced correction restricts to the concrete first reduced
Bar–Natan differential on ordinary homology. -/
theorem include_firstDifferential (h : (LinearizedCube.complex word).Homology) :
    correctionOnHomology word (includeHomology word h) =
      includeHomology word (BarNatanConjugation.firstDifferential h) := by
  refine Quotient.inductionOn h ?_
  intro z
  exact congrArg (Quotient.mk _) (Subtype.ext (include_correction z.val))

theorem correction_eq_bockstein_commutator (h : (complex word).Homology) :
    correctionOnHomology word h = (complex word).addClasses
      (bockstein word (raiseOnHomology word h)) (raiseOnHomology word (bockstein word h)) := by
  rw [unreduced_bockstein_relation]
  generalize raiseOnHomology word (bockstein word h) = a
  generalize correctionOnHomology word h = b
  refine Quotient.inductionOn₂ a b ?_
  intro x y
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change y.val = add (add x.val y.val) x.val
  rw [add_comm x.val y.val, add_assoc, add_self, add_zero]

/-- Nonvanishing of the first reduced differential forces the actual
unreduced first Bockstein to be nonzero. -/
theorem bockstein_nonzero_of_firstDifferential (h : (LinearizedCube.complex word).Homology)
    (nonzero : BarNatanConjugation.firstDifferential h ≠ (LinearizedCube.complex word).zeroClass) :
    ∃ z, bockstein word z ≠ (complex word).zeroClass := by
  apply Classical.byContradiction
  intro none
  have zero (u : (complex word).Homology) : bockstein word u = (complex word).zeroClass :=
    Classical.byContradiction (fun notZero => none ⟨u, notZero⟩)
  have vanishes : correctionOnHomology word (includeHomology word h) = (complex word).zeroClass := by
    rw [correction_eq_bockstein_commutator, zero (raiseOnHomology word (includeHomology word h)),
      zero (includeHomology word h), raiseOnHomology_zero]
    rfl
  rw [include_firstDifferential, ← includeHomology_zero] at vanishes
  exact nonzero (includeHomology_injective vanishes)

end Jones.Khovanov.UnreducedCube

namespace Jones.Khovanov.Reduction

/-- An accepted reduced first-differential witness forces a nonzero
first Bockstein on the actual unreduced braid cube. -/
theorem unreduced_bockstein_nonzero_of_checkFirstDifferential (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true) :
    ∃ h, UnreducedCube.bockstein b.word h ≠ (UnreducedCube.complex b.word).zeroClass := by
  obtain ⟨h, _, nonzero⟩ := checkFirstDifferential_sound b degree source target dual accepted
  exact UnreducedCube.bockstein_nonzero_of_firstDifferential h nonzero

/-- A packed first-differential witness certifies a nonzero integral
unreduced homology class killed by two, expressed by its cocycle and
integral boundaries. -/
theorem unreduced_integral_two_torsion_of_checkFirstDifferential (b : Braid) (degree : Int × Int)
    (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true) :
    ∃ v : UnreducedCube.State b.word → Int, UnreducedCube.signedDifferential v = (fun _ => 0) ∧
      (∃ w, UnreducedCube.signedDifferential w = fun t => 2 * v t) ∧
      ¬ (∃ w, UnreducedCube.signedDifferential w = v) := by
  obtain ⟨h, nonzero⟩ := unreduced_bockstein_nonzero_of_checkFirstDifferential b degree source target dual accepted
  apply Classical.byContradiction
  intro noTorsion
  apply nonzero
  refine UnreducedCube.bockstein_zero_of_no_two_torsion (fun v cycle bound => ?_) h
  exact Classical.byContradiction (fun noBoundary => noTorsion ⟨v, cycle, bound, noBoundary⟩)

end Jones.Khovanov.Reduction
