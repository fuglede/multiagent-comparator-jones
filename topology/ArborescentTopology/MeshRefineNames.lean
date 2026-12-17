import ArborescentTopology.MeshRefineHits

/-!
# The crossing bijection preserves both the orientation and the overpassing strand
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

def names (t : Refines h P Q) (S : Set Bool) : Cross P S ≃ Cross Q S :=
  { toFun := fun a => ⟨(h.tail a.val.1,h.head a.val.2),
      by rw [h.tail_side];exact a.prop.1,by rw [h.head_side];exact a.prop.2.1,t.raise a.prop.2.2⟩
    invFun := fun a => ⟨(f a.val.1,f a.val.2),
      by rw [h.strand];exact a.prop.1,by rw [h.strand];exact a.prop.2.1,t.lower a.prop.2.2⟩
    left_inv := fun a => Subtype.ext (Prod.ext (h.at_tail _) (h.at_head _))
    right_inv := fun a => Subtype.ext (Prod.ext (t.endpoints a.prop.2.2).1.symm
      (t.endpoints a.prop.2.2).2.symm) }

omit [NeZero M] in
theorem tail_order (t : Refines h P Q) (s : Axis) (k l) :
    s.get (Q (h.tail k)) < s.get (Q (h.tail l)) ↔ s.get (P k) < s.get (P l) := by
  by_cases a : k = l
  · simp [a]
  rw [t.order s (by rwa [h.at_tail,h.at_tail]),h.at_tail,h.at_tail]

theorem head_order (t : Refines h P Q) (s : Axis) (k l) :
    s.get (Q (h.head k)) < s.get (Q (h.head l)) ↔ s.get (P k) < s.get (P l) := by
  by_cases a : k = l
  · simp [a]
  rw [t.order s (by rwa [h.at_head,h.at_head]),h.at_head,h.at_head]

theorem across (t : Refines h P Q) (s : Axis) (e : k ≠ l) :
    s.get (Q (h.tail k)) < s.get (Q (h.head l)) ↔ s.get (P k) < s.get (P l) := by
  rw [t.order s (by rwa [h.at_tail,h.at_head]),h.at_tail,h.at_head]

theorem across_rev (t : Refines h P Q) (s : Axis) (e : k ≠ l) :
    s.get (Q (h.head l)) < s.get (Q (h.tail k)) ↔ s.get (P l) < s.get (P k) := by
  rw [t.order s (by rw [h.at_tail,h.at_head];exact e.symm),h.at_tail,h.at_head]

theorem forward_eq (t : Refines h P Q) (k l) :
    forward Q (h.tail k,h.head l) = forward P (k,l) := by
  have a := (succ_ne h.coarse k).symm
  have b : pred l ≠ l := fun e => succ_ne h.coarse l ((congrArg succ e).symm.trans (succ_pred _))
  have c : succ (h.tail k) = h.head (succ k) := by rw [Blocks.head,pred_succ]
  have u := t.across .x a
  have v := t.across_rev .x a
  have r := t.across .y b
  have w := t.across_rev .y b
  simp only [Axis.get] at u v r w
  simp only [forward,dx,dy,mul_pos_iff,sub_pos,sub_neg,h.pred_head,c,u,v,r,w]

end Refines

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
