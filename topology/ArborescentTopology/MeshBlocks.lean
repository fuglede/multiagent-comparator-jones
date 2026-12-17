import ArborescentTopology.WindowTransport

/-!
# Subdividing the indices of either component into successive nonempty blocks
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

variable {M N : ℕ} [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

structure Blocks (f : Index N → Index M) : Prop where
  coarse : 1 < M
  fine : 1 < N
  strand : ∀ i, (f i).1 = i.1
  onto : Function.Surjective f
  monotone : ∀ i j, i.1 = j.1 → i.2.val ≤ j.2.val → (f i).2.val ≤ (f j).2.val

namespace Blocks

theorem fiber (h : Blocks f) (k) :
    ∃ i, f i = k ∧ ∀ j, f j = k → j.2.val ≤ i.2.val := by
  obtain ⟨i,t⟩ := h.onto k
  exact exists_max_image {i | f i = k} (fun i => i.2.val) (toFinite _) ⟨i,t⟩

def tail (h : Blocks f) (k : Index M) : Index N := (h.fiber k).choose

theorem at_tail (h : Blocks f) (k) : f (h.tail k) = k := (h.fiber k).choose_spec.1

theorem tail_max (h : Blocks f) (i) : i.2.val ≤ (h.tail (f i)).2.val :=
  (h.fiber (f i)).choose_spec.2 i rfl

theorem tail_inj (h : Blocks f) : Function.Injective h.tail :=
  Function.LeftInverse.injective h.at_tail

theorem tail_side (h : Blocks f) (k) : (h.tail k).1 = k.1 := by rw [← h.strand,h.at_tail]

omit [NeZero N] in
theorem strict (h : Blocks f) (e : i.1 = j.1) (t : (f i).2.val < (f j).2.val) :
    i.2.val < j.2.val :=
  lt_of_not_ge (fun a => t.not_ge (h.monotone j i e.symm a))

theorem tail_lt [NeZero M] (h : Blocks f) (t : k.1 = l.1) :
    (h.tail k).2.val < (h.tail l).2.val ↔ k.2.val < l.2.val := by
  have e : (h.tail k).1 = (h.tail l).1 := by rw [h.tail_side,h.tail_side,t]
  constructor
  · intro a
    have d := h.monotone _ _ e a.le
    rw [h.at_tail,h.at_tail] at d
    exact d.lt_of_ne (fun v => a.ne (by rw [show k = l from Prod.ext t (ZMod.val_injective _ v)]))
  intro a
  exact h.strict e (by rw [h.at_tail,h.at_tail];exact a)

omit [NeZero N] in
theorem at_zero (h : Blocks f) (t : i.2.val = 0) : (f i).2.val = 0 := by
  obtain ⟨j,e⟩ := h.onto (i.1,0)
  have a : j.1 = i.1 := by rw [← h.strand,e]
  have u := h.monotone i j a.symm (by omega)
  simpa [e] using u

theorem at_top [NeZero M] (h : Blocks f) (t : i.2.val + 1 = N) : (f i).2.val + 1 = M := by
  obtain ⟨j,e⟩ := h.onto (i.1,((M-1 : ℕ) : ZMod M))
  have a : j.1 = i.1 := by rw [← h.strand,e]
  have u := h.monotone j i a (by have := j.2.val_lt;omega)
  have b := h.coarse
  simp only [e,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : M-1 < M)] at u
  have := (f i).2.val_lt
  omega

end Blocks

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
