import ArborescentTopology.MeshTails

/-!
# The unique long horizontal and vertical legs of each block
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

namespace Blocks

def head (h : Blocks f) (k) := succ (h.tail (pred k))

omit [NeZero M] in
theorem pred_head (h : Blocks f) (k) : pred (h.head k) = h.tail (pred k) := pred_succ _

theorem next_tail (h : Blocks f) (k) : f (succ (h.tail k)) = succ k := by
  have t := h.next ((h.boundary (h.tail k)).mpr (by rw [h.at_tail]))
  rwa [h.at_tail] at t

theorem at_head (h : Blocks f) (k) : f (h.head k) = k := by rw [head,h.next_tail,succ_pred]

theorem head_side (h : Blocks f) (k) : (h.head k).1 = k.1 := by rw [← h.strand,h.at_head]

theorem head_inj (h : Blocks f) : Function.Injective h.head :=
  Function.LeftInverse.injective h.at_head

theorem entry (h : Blocks f) (e : f (pred i) ≠ f i) : i = h.head (f i) := by
  have t : f (pred i) ≠ f (succ (pred i)) := by rwa [succ_pred]
  have w := h.next t
  rw [succ_pred] at w
  rw [head,w,pred_succ,← (h.boundary _).mp t,succ_pred]

theorem end_max (h : Blocks f) (e : f i = f j) (t : f i ≠ f (succ i)) :
    j.2.val ≤ i.2.val := by
  have g := h.tail_max j
  rwa [← e,← (h.boundary i).mp t] at g

theorem no_between (h : Blocks f) (e : f i = f j) :
    ¬ (i.2.val < j.2.val ∧ j.2.val < (succ i).2.val) := by
  by_cases a : f i = f (succ i)
  · rw [h.unwrap a]
    omega
  exact fun b => b.1.not_ge (h.end_max e a)

theorem split (h : Blocks f) (i) :
    f (succ i) = f i ∨ f (succ i) = succ (f i) := by
  by_cases a : f i = f (succ i)
  · exact .inl a.symm
  exact .inr (h.next a)

end Blocks

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
