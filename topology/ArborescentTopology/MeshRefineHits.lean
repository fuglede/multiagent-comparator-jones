import ArborescentTopology.MeshRefine

/-!
# Every crossing of a refined grid is between two original legs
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

theorem distinct (t : Refines h P Q) (w : Hit Q i j) : f i ≠ f j := by
  intro e
  have a := t.row_gap e w.1
  by_cases b : f i = f (succ i)
  · have m : (succ i).2.val = i.2.val + 1 := h.unwrap b
    have d : (succ i).2.val ≠ j.2.val := by
      intro c
      have u : (succ i).1 = j.1 := by rw [← h.strand,← h.strand,← b,e]
      exact w.indices.2.1 (Prod.ext u (ZMod.val_injective _ c))
    have l := t.row _ _ (b.symm.trans e) (by omega)
    rw [← b,← t.row_direction] at l
    rcases w.1 with ⟨x,y⟩|⟨x,y⟩
    · exact y.not_gt (l.mpr (x.trans y))
    exact (x.trans y).not_gt (l.mp x)
  exact a.not_ge (h.end_max e b)

theorem endpoints (t : Refines h P Q) (w : Hit Q i j) :
    i = h.tail (f i) ∧ j = h.head (f j) := by
  have a := t.distinct w
  exact ⟨(h.boundary i).mp (fun u => a (t.separated .x u w.1)),
    h.entry (fun u => a ((t.separated .y u w.2).symm.trans u))⟩

theorem hit_iff (t : Refines h P Q) (a : k ≠ l) (d : k ≠ pred l) :
    Hit Q (h.tail k) (h.head l) ↔ Hit P k l := by
  have b : succ k ≠ l := fun e => d (by rw [← e,pred_succ])
  have u := t.leg (i:=h.tail k) (j:=succ (h.tail k)) (k:=h.head l) .x
    (by rwa [h.at_tail,h.at_head]) (by rwa [h.next_tail,h.at_head])
  have v := t.leg (i:=pred (h.head l)) (j:=h.head l) (k:=h.tail k) .y
    (by rw [h.pred_head,h.at_tail,h.at_tail];exact d.symm) (by rw [h.at_head,h.at_tail];exact a.symm)
  simp only [h.at_tail,h.at_head,h.next_tail,h.pred_head] at u v
  rw [← h.pred_head] at v
  exact and_congr u v

theorem lower (t : Refines h P Q) (w : Hit Q i j) : Hit P (f i) (f j) := by
  obtain ⟨a,b⟩ := t.endpoints w
  have d : f i ≠ pred (f j) := by
    intro e
    apply w.indices.2.2
    exact a.trans (by rw [e,← h.pred_head,← b])
  exact (t.hit_iff (t.distinct w) d).mp (by rwa [← a,← b])

theorem raise (t : Refines h P Q) (w : Hit P k l) : Hit Q (h.tail k) (h.head l) :=
  (t.hit_iff w.indices.1 w.indices.2.2).mpr w

end Refines

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
