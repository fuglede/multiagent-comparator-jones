import Proofs.KhovanovRankFiveWidthFourTables
import Proofs.KhovanovFilteredAcyclicity

namespace Jones.Khovanov.Reduction

open Pivot
open BarNatanConjugation (monomialComplex)

private theorem injective_of_nodup_complete_map {α β : Type} (ls : List α) (f : α → β)
    (complete : ∀ a, a ∈ ls) (nodup : (ls.map f).Nodup) : Function.Injective f := by
  intro a b eq
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp (complete a)
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp (complete b)
  have hit : (ls.map f)[i.val]'(by simp) = (ls.map f)[j.val]'(by simp) := by
    rw [List.getElem_map, List.getElem_map]
    change f (ls.get i) = f (ls.get j)
    rwa [hi, hj]
  have same := Fin.ext (nodup.getElem_inj.mp hit)
  exact hi.symm.trans (same ▸ hj)

/-- When the rank-five mod-two table has distinct bidegrees and the
canonical level is zero, a filtration cut that separates the free
generator from all four paired generators gives an acyclic subcomplex
or quotient on the side containing the pairs. -/
theorem rank_five_acyclic_cuts_of_zero_level (b : Braid) (knot : IsKnot b)
    (rank : (homologyDegrees b).length = 5) (nodup : (homologyDegrees b).Nodup)
    (levelZero : ∀ q, canonicalClassAbove b q ↔ q ≤ 0) :
    (∀ q : Int, 0 < q → (∀ g ∈ homologyDegrees b, g ≠ (0,0) → q ≤ g.2) →
      AcyclicAbove (monomialComplex b.word) (fun s => s.bidegree.2) q) ∧
    (∀ q : Int, q ≤ 0 → (∀ g ∈ homologyDegrees b, g ≠ (0,0) → g.2 < q) →
      AcyclicBelow (monomialComplex b.word) (fun s => s.bidegree.2) q) := by
  let c := (braidNormalForm b).terminal
  let model := braidFilteredModel b
  let grade (t : c.Index) := (c.degree t).2
  have length : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨e,f,s,first,second,table,threshold⟩ := rank_five_selected_pivots c.nodes c.nodup c.complete length
    c.degree (transferredOneCoordinate b knot) model.homologicalShift model.raises
    (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  have transported (q : Int) : canonicalClassAbove b q ↔ q ≤ s := model.classAbove_iff.trans (threshold q)
  have zeroLevel : s = 0 := Int.le_antisymm ((levelZero s).mp ((transported s).mpr (Int.le_refl _)))
    ((transported 0).mp ((levelZero 0).mpr (Int.le_refl _)))
  rw [zeroLevel] at table
  have tableNodup := table.nodup_iff.mp nodup
  have tail (g : Int × Int) (mem : g ∈ [c.degree e.source,c.degree e.target,c.degree f.source.val,c.degree f.target.val]) :
      g ∈ homologyDegrees b ∧ g ≠ (0,0) := by
    refine ⟨table.mem_iff.mpr (List.mem_cons_of_mem _ mem), ?_⟩
    intro eq
    exact (List.nodup_cons.mp tableNodup).1 (eq ▸ mem)
  have injective := injective_of_nodup_complete_map c.nodes c.degree c.complete nodup
  have final (t : f.Surviving) : c.degree t.val.val = (0,0) := by
    have mem : c.degree t.val.val ∈ homologyDegrees b := List.mem_map_of_mem (c.complete _)
    have eSource : c.degree t.val.val ≠ c.degree e.source := fun eq => t.val.property.1 (injective eq)
    have eTarget : c.degree t.val.val ≠ c.degree e.target := fun eq => t.val.property.2 (injective eq)
    have fSource : c.degree t.val.val ≠ c.degree f.source.val := fun eq => t.property.1 (Subtype.ext (injective eq))
    have fTarget : c.degree t.val.val ≠ c.degree f.target.val := fun eq => t.property.2 (Subtype.ext (injective eq))
    simpa only [List.mem_cons, List.not_mem_nil, or_false, eSource, eTarget, fSource, fTarget] using table.mem_iff.mp mem
  have raiseE : RaisesFiltration grade (grade e.target - grade e.source) model.transferred :=
    differential_raises_from_columns c.nodes c.nodup c.complete
      (fun _ _ => minimumEntry_bound c.complete first _ model.homologicalShift)
  have adjacent : RaisesDegree (fun t : e.Surviving => (c.degree t.val).1) e.reduced :=
    e.reduced_raises_degree (degree_nonzero model.homologicalShift e.nonzero) model.homologicalShift
  have complete (t : e.Surviving) : t ∈ e.remaining c.nodes := (e.mem_remaining _ _).mpr (c.complete t.val)
  have raiseF : RaisesFiltration (fun t : e.Surviving => grade t.val)
      (grade f.target.val - grade f.source.val) e.reduced :=
    differential_raises_from_columns (e.remaining c.nodes) (e.remaining_nodup _ c.nodup) complete
      (fun _ _ => minimumEntry_bound complete second _ adjacent)
  constructor
  · intro q zeroBelow nonfree
    apply braidFilteredModel_acyclicAbove b q
    have eSide : grade e.source < q → grade e.target < q := by
      intro below
      obtain ⟨mem,ne⟩ := tail (c.degree e.source) (by simp)
      exact (Int.not_lt_of_ge (nonfree _ mem ne) below).elim
    have fSide : grade f.source.val < q → grade f.target.val < q := by
      intro below
      obtain ⟨mem,ne⟩ := tail (c.degree f.source.val) (by simp)
      exact (Int.not_lt_of_ge (nonfree _ mem ne) below).elim
    apply e.acyclicAbove_of_reduced (Int.le_refl _) raiseE eSide
    apply f.acyclicAbove_of_reduced (Int.le_refl _) raiseF fSide
    exact acyclicAbove_of_all_below _ _ _ (fun t => by simpa only [grade, final t] using zeroBelow)
  · intro q zeroAbove nonfree
    apply braidFilteredModel_acyclicBelow b q
    have eSide : grade e.source < q → grade e.target < q := by
      intro _
      obtain ⟨mem,ne⟩ := tail (c.degree e.target) (by simp)
      exact nonfree _ mem ne
    have fSide : grade f.source.val < q → grade f.target.val < q := by
      intro _
      obtain ⟨mem,ne⟩ := tail (c.degree f.target.val) (by simp)
      exact nonfree _ mem ne
    apply e.acyclicBelow_of_reduced (Int.le_refl _) raiseE eSide
    apply f.acyclicBelow_of_reduced (Int.le_refl _) raiseF fSide
    exact acyclicBelow_of_all_above _ _ _ (fun t => by simpa only [grade, final t] using zeroAbove)

end Jones.Khovanov.Reduction
