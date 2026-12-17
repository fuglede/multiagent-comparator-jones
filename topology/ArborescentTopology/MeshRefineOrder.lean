import ArborescentTopology.MeshRefineNames

/-!
# Preservation of cyclic order under subdivision
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {M N : ℕ} [NeZero M] [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

variable {h : Blocks f} {s : Axis}

namespace Refines

theorem arc (t : Refines h P Q) (a : Cross P S × Bool) :
    arcIndex (label (t.names S) a) = h.tail (arcIndex a) := by
  rcases a with ⟨a,_|_⟩
  · rfl
  exact h.pred_head _

theorem component (t : Refines h P Q) (a : Cross P S × Bool) :
    (visit a).1 = (visit (label (t.names S) a)).1 := by
  rw [← arc_first,← arc_first,t.arc,h.tail_side]

theorem time_iff (t : Refines h P Q) (a b : Cross P S × Bool)
    (e : arcIndex a = arcIndex b) :
    moment a < moment b ↔
      moment (label (t.names S) a) < moment (label (t.names S) b) := by
  rcases a with ⟨⟨⟨i,j⟩,u⟩,_|_⟩ <;> rcases b with ⟨⟨⟨k,l⟩,v⟩,_|_⟩
  · change i = k at e
    subst k
    have d := t.row_direction (h.tail i)
    rw [h.at_tail] at d
    have a := t.head_order .x
    simp only [Axis.get] at a
    simp only [moment,label,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
      Bool.false_eq_true,ite_false,names,Equiv.coe_fn_mk,early_lt_early,d,a]
  · exact iff_of_true (early_lt_late _ _) (early_lt_late _ _)
  · exact iff_of_false (not_lt.mpr (early_lt_late _ _).le) (not_lt.mpr (early_lt_late _ _).le)
  change pred j = pred l at e
  have b : j = l := by simpa only [succ_pred] using congrArg succ e
  subst l
  have d := t.across .y (show pred j ≠ j from fun w =>
    succ_ne h.coarse j ((congrArg succ w).symm.trans (succ_pred _)))
  have a := t.tail_order .y
  simp only [Axis.get] at d a
  simp only [moment,label,Equiv.prodCongr_apply,Prod.map_apply,Equiv.refl_apply,
    ite_true,names,Equiv.coe_fn_mk,late_lt_late,h.pred_head,d,a]

theorem visit_order (t : Refines h P Q) (S) :
    SameOrder (visit (P:=P) (S:=S)) (visit ∘ label (t.names S)) := by
  refine same_order t.component rank_valid (fun a => rank_valid _) ?_
  intro a b w
  have v := ((t.component a).symm.trans w).trans (t.component b)
  have e := ((arc_first a).trans w).trans (arc_first b).symm
  rw [rank_lt a b w,rank_lt _ _ v,t.arc,t.arc,h.tail_lt e,h.tail_inj.eq_iff]
  exact or_congr_right (and_congr_right (t.time_iff a b))

end Refines

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
