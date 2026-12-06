import Proofs.KhovanovRationalAcyclicCut

/-! A least-gap decomposition produces a linear functional supported
at or below the largest filtration degree of nonzero homology. -/

namespace Jones.Khovanov.RationalFiltration.FilteredDecomposition

open RationalHomology (Complex)
open RationalBarNatan (ofLinear)

variable {α : Type} [DecidableEq α] {weight : α → Int} {d : Linear α}

/-- At the maximal surviving level, a functional detects a cycle,
vanishes on boundaries, and annihilates all cochains above that level. -/
theorem exists_evaluation (decomposition : FilteredDecomposition weight d)
    (square : ∀ v, d (d v) = RationalFiltration.zero) (q : Int)
    (highest : (ofLinear d square).HasNonzeroClassAbove weight q)
    (next : ¬ (ofLinear d square).HasNonzeroClassAbove weight (q + 1)) :
    ∃ evaluate : Linear α Unit,
      (∀ v, evaluate (d v) () = 0) ∧
      (∀ v, Filtered weight (q + 1) v → evaluate v () = 0) ∧
      ∃ z : (ofLinear d square).Cycle, evaluate z.val () ≠ 0 := by
  induction decomposition with
  | @zero β inst w δ vanishes =>
    obtain ⟨s,hs⟩ := (Linear.hasNonzeroClassAbove_of_zero δ square vanishes w q).mp highest
    have low : ¬ q + 1 ≤ w s := fun greater =>
      next ((Linear.hasNonzeroClassAbove_of_zero δ square vanishes w (q + 1)).mpr ⟨s,greater⟩)
    let read : Linear β Unit := ⟨fun v _ => v s, fun _ _ => rfl, fun _ _ => rfl⟩
    refine ⟨read, fun v => congrFun (vanishes v) s, fun v above => above s (by omega), ?_⟩
    exact ⟨⟨basisVector s, vanishes _⟩, by
      change basisVector s s ≠ 0
      simp [basisVector]⟩
  | @pair β inst w δ e least ordered remaining ih =>
    let ds := e.reduced_square square
    have smallerHigh := (e.underlyingAbove_iff square least q).mp highest
    have smallerNext := fun yes => next ((e.underlyingAbove_iff square least (q + 1)).mpr yes)
    obtain ⟨read, kills, bound, z, nonzero⟩ := ih ds smallerHigh smallerNext
    refine ⟨read.comp e.retraction, ?_, ?_, ⟨(e.underlyingInclusion square).cycle z, ?_⟩⟩
    · intro v
      change read (e.retraction (δ v)) () = 0
      rw [e.retraction_chain square]
      exact kills _
    · intro v high
      apply bound
      intro t below
      exact e.retraction_preserves least (q + 1) v high t (Int.lt_of_lt_of_le below (by omega))
    · let u : Cochain e.Surviving := z.val
      change read (e.retraction (e.inclusion u)) () ≠ 0
      rw [e.retraction_inclusion square u]
      exact nonzero

end Jones.Khovanov.RationalFiltration.FilteredDecomposition

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube
open RationalFiltration (Linear RaisesBy exists_filteredDecomposition)

/-- A rational canonical functional with support at quantum degrees at
most the maximum filtration level of nonzero homology. -/
theorem exists_rationalCanonical_evaluation (b : Braid) (knot : IsKnot b) :
    ∃ a : State b.word → Rat,
      (∀ v : State b.word → Rat, ((states b.word).map fun t => specializedDifferential b.word v t * a t).sum = 0) ∧
      (∀ t, rationalCanonicalLevel b knot < t.bidegree.2 → a t = 0) ∧
      ∃ z : (specializedComplex b.word).Cycle, ((states b.word).map fun t => z.val t * a t).sum ≠ 0 := by
  let q := rationalCanonicalLevel b knot
  let D := specializedDifferential b.word
  have filtered : RaisesBy (fun s : State b.word => s.bidegree.2) (fun s => s.bidegree.2) 0 D := by
    intro cutoff v support t below
    change t.bidegree.2 < cutoff + 0 at below
    exact specialized_preserves_quantum b knot cutoff v support t (by simpa only [Int.add_zero] using below)
  obtain ⟨decomposition⟩ := exists_filteredDecomposition (states b.word) mem_states (states_nodup b.word)
    (fun s => s.bidegree.2) (fun s => s.bidegree.1) D specializedDifferential_square
    specializedDifferential_graded filtered
  have highest := (rationalCanonicalClassAbove_iff b knot q).mpr (Int.le_refl _)
  have next : ¬ rationalCanonicalClassAbove b (q + 1) := by
    intro h
    have impossible := (rationalCanonicalClassAbove_iff b knot _).mp h
    change q + 1 ≤ q at impossible
    omega
  obtain ⟨evaluate,kills,bound,z,nonzero⟩ :=
    decomposition.exists_evaluation specializedDifferential_square q highest next
  let a (t : State b.word) := evaluate (RationalFiltration.basisVector t) ()
  have column (v : State b.word → Rat) : evaluate v () = ((states b.word).map fun t => v t * a t).sum :=
    congrFun (evaluate.by_columns (states b.word) mem_states (states_nodup b.word) v) ()
  refine ⟨a, fun v => (column (D v)).symm.trans (kills v), ?_, ⟨z,?_⟩⟩
  · intro t above
    apply bound
    intro s low
    change s.bidegree.2 < q + 1 at low
    exact ite_eq_right (fun h => by have eq := congrArg (fun u : State b.word => u.bidegree.2) h; omega)
  · exact fun eq => nonzero ((column z.val).trans eq)

end Jones.Khovanov.RationalBarNatan
