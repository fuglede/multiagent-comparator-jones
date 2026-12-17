import ArborescentTopology.MeshBlocks

/-!
# Successors of the last indices of consecutive blocks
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

theorem unwrap (h : Blocks f) (e : f i = f (succ i)) :
    (succ i).2.val = i.2.val + 1 := by
  rcases succ_val h.fine i with a|⟨a,b⟩
  · exact a
  have t := h.at_zero a
  rw [← e] at t
  have m := h.coarse
  have l := h.at_top b
  omega

theorem boundary (h : Blocks f) (i) : f i ≠ f (succ i) ↔ i = h.tail (f i) := by
  constructor
  · intro e
    have a : i.1 = (h.tail (f i)).1 := by rw [h.tail_side,h.strand]
    rcases (h.tail_max i).eq_or_lt with q|q
    · exact Prod.ext a (ZMod.val_injective _ q)
    rcases succ_val h.fine i with b|⟨_,b⟩
    · have l := h.monotone i (succ i) rfl (by omega)
      have t := h.monotone (succ i) (h.tail (f i)) a (by omega)
      rw [h.at_tail] at t
      exact False.elim (e (Prod.ext (by rw [h.strand,h.strand];rfl)
        (ZMod.val_injective _ (le_antisymm l t))))
    have := (h.tail (f i)).2.val_lt
    omega
  intro t e
  have b := h.tail_max (succ i)
  rw [← e,← t,h.unwrap e] at b
  omega

omit [NeZero N] in
theorem next_val (h : Blocks f) (e : f i ≠ f (succ i))
    (t : (succ i).2.val = i.2.val + 1) : (f (succ i)).2.val = (f i).2.val + 1 := by
  have a : (f i).2.val < (f (succ i)).2.val :=
    (h.monotone i (succ i) rfl (by omega)).lt_of_ne
      (fun r => e (Prod.ext (by rw [h.strand,h.strand];rfl) (ZMod.val_injective _ r)))
  by_contra v
  obtain ⟨j,u⟩ := h.onto (i.1,(((f i).2.val+1 : ℕ) : ZMod M))
  have b : j.1 = i.1 := by rw [← h.strand,u]
  have c : (f j).2.val = (f i).2.val + 1 := by
    rw [u,ZMod.val_natCast,Nat.mod_eq_of_lt (by have := (f (succ i)).2.val_lt;omega)]
  have l := h.strict (j:=j) b.symm (by omega)
  have w := h.strict (j:=succ i) b (by omega)
  omega

theorem next (h : Blocks f) (e : f i ≠ f (succ i)) : f (succ i) = succ (f i) := by
  refine Prod.ext (by rw [h.strand];exact (h.strand i).symm)
    (ZMod.val_injective M ?_)
  rcases succ_val h.fine i with t|⟨a,b⟩
  · rw [h.next_val e t]
    rcases succ_val h.coarse (f i) with t|⟨_,c⟩
    · exact t.symm
    have := (f (succ i)).2.val_lt
    have := h.next_val e t
    omega
  rw [h.at_zero a]
  rcases succ_val h.coarse (f i) with t|⟨c,_⟩
  · have := (succ (f i)).2.val_lt
    have := h.at_top b
    omega
  exact c.symm

end Blocks

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
