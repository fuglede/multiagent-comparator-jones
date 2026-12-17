import ArborescentTopology.TwistRegular

/-!
# Cutting the source clock immediately after the region of extra twists
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

structure Clock (R : Route n) (u : Visit n → ℝ) (a : ℝ) : Prop where
  inside : ∀ i, u i ∈ Ioo (0:ℝ) a
  inj : Function.Injective u
  head : ∀ i, R.first = some i → ∀ j, u i ≤ u j
  path : ∀ i j, InFront (u i) (u (R.cycle i)) (u j)

theorem route_for {π : Equiv.Perm (Visit n)}
    (p : ∀ i, u i ∈ Ioo (0:ℝ) a) (l : a ≤ 2) (t : Function.Injective u)
    (q : Next (phase ∘ u) π) :
    ∃ R : Route n, R.cycle = π ∧ Clock R u a := by
  have b (i) : u i ∈ Ico (0:ℝ) 2 := ⟨(p i).1.le,(p i).2.trans_le l⟩
  have y : Function.Injective (phase ∘ u) := fun i j h =>
    t ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p:=(2:ℝ)) (a:=0) (by simpa using b i)
      (by simpa using b j)).mp h)
  have f : Cyclic π := fun _ => q.all y
  have w (i j) := (inFront (b i) (b (π i)) (b j)).mp (q i j)
  rcases isEmpty_or_nonempty (Visit n) with k|k
  · exact ⟨⟨π,f,none,fun i => isEmptyElim i⟩,rfl,⟨p,t,fun i => isEmptyElim i,w⟩⟩
  obtain ⟨i,e⟩ := Finite.exists_min u
  refine ⟨⟨π,f,some i,fun _ => by simp⟩,rfl,⟨p,t,?_,w⟩⟩
  intro j z
  exact Option.some.inj z ▸ e

theorem Clock.last (h : Clock R u a) (i : Visit n) :
    some (R.cycle i) = R.first ↔ ¬u i < u (R.cycle i) := by
  refine ⟨fun p => (h.head _ p.symm i).not_gt,fun t => ?_⟩
  obtain ⟨j,e⟩ := Option.ne_none_iff_exists'.mp (R.found i)
  have v := h.path i j
  rw [InFront,ite_eq_right t] at v
  have w : R.cycle i = j := h.inj (le_antisymm (not_lt.mp v.2) (h.head _ e _))
  rw [w,e]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
