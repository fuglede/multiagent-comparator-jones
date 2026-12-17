import ArborescentTopology.LineSlide

/-!
# Selecting intermediate heights for a change in a braid projection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

variable {N : Type} {loop : Bool} {f g : I → N → Plane} {h : I → N → ℝ}

def raised (f : I → N → Plane) (h : I → N → ℝ) (t : I) (i : N) := ((f t i).1,h t i)

def Over (f : I → N → Plane) (h : I → N → ℝ) := ∀ t i j, i ≠ j →
  (f t i).1 = (f t j).1 → Ordered (f t i).2 (f t j).2 (h t i) (h t j)

structure Level (loop : Bool) (f g : I → N → Plane) (h : I → N → ℝ) : Prop where
  cont : ∀ i, Continuous fun t => h t i
  over : Over f h
  final : Over g h
  distinct : ∀ t i j, i ≠ j → Ordered (f t i).1 (f t j).1 (g t i).1 (g t j).1 ∨ h t i ≠ h t j
  fixed : loop = false → ∀ t, t = 0 ∨ t = 1 → f t = g t ∧ ∀ i, h t i = (f t i).2
  closes : loop = true → ∃ e : Equiv.Perm N, f 1 = f 0 ∘ e ∧ g 1 = g 0 ∘ e ∧ h 1 = h 0 ∘ e

theorem Over.lift (a : Over f h) : Safe f (raised f h) := by
  intro t i j n
  by_cases v : (f t i).1 = (f t j).1
  · exact .inr (a _ _ _ n v)
  exact .inl (.self v)

theorem Level.extend [Finite N] (k : Level loop f g h) (a : Moving f) (b : Moving g) :
    Carries loop (pattern f) (pattern g) := by
  have v : Safe (raised f h) (raised g h) :=
    fun t i j n => (k.distinct t i j n).imp id Ordered.self
  have l : Moving (raised f h) := fun i => (a i).fst.prodMk (k.cont i)
  have r : Moving (raised g h) := fun i => (b i).fst.prodMk (k.cont i)
  refine (k.over.lift.extend a l ?_).trans
    ((v.extend l r ?_).trans (k.final.lift.extend b r ?_).symm)
  all_goals
    constructor
    · intro w t m
      obtain ⟨j,o⟩ := k.fixed w t m
      funext i
      simp only [raised,o,j,Prod.mk.eta]
    intro w
    obtain ⟨e,j,u,m⟩ := k.closes w
    refine ⟨e,?_,?_⟩ <;> funext i <;> simp only [raised,j,u,m,Function.comp_apply]

end Jones.Arborescent.Pillow.Geometry.Weave
