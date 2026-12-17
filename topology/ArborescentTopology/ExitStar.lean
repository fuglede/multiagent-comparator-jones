import ArborescentTopology.ExitSpokes

/-!
# Separation of the redrawn arms, including at the join to the unmodified arcs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

variable {f : ℝ → Plane} {d t : ℝ} {Q : Plane → Plane} {U : Set Plane}

variable {α : Type} {A : α → ℝ → Plane} {D : α → Plane} {T : α → ℝ}
    {W : α → I → Angle} {i j : α}

structure Star (x : Plane) (A : α → ℝ → Plane) (D : α → Plane) (d r : ℝ)
    (T : α → ℝ) (B : α → ℝ → Plane) : Prop where
  pos : 0 < r
  short : ∀ i, T i ∈ Ioo (0:ℝ) d
  cont : ∀ i, Continuous (B i)
  center : ∀ i, B i 0 = x
  germ : ∀ i, ∀ᶠ s in 𝓝 (0:ℝ), B i s = x + s • D i
  join : ∀ i, B i (T i) = A i (T i)
  inner : ∀ i s, s ∈ Ioc 0 (T i) → SumBall.norm (B i s - x) ∈ Ioc 0 r
  outer : ∀ i s, s ∈ Ioc (T i) d → r < SumBall.norm (A i s - x)
  separate : ∀ i j s t, s ∈ Ioc 0 (T i) → t ∈ Ioc 0 (T j) →
    B i s = B j t → i = j ∧ s = t

theorem Exits.star (h : Exits x A (arg ∘ D) d r T W) (g : ∀ i, D i ≠ 0) :
    Star x A D d r T (spoke x D r T W) := by
  refine ⟨h.pos,fun i => (h.last i).inside,h.spoke_cont,h.spoke_zero,fun i => h.initial (g i),
    h.spoke_end,?_,fun i => (h.last i).beyond,?_⟩
  · intro i s k
    rw [h.radius g k.1]
    have b := h.rises g i k.1
    have e := (h.rises g i).monotone k.2
    exact ⟨(speed_zero _ _ h.pos).symm.trans_lt b,
      e.trans_eq (speed_final _ _ (h.last i).inside.1)⟩
  intro i j s t p q e
  have b := congrArg (fun y => SumBall.norm (y-x)) e
  rw [h.radius g p.1,h.radius g q.1] at b
  have v := h.rises g j q.1
  rw [show time D r T j 0 = 0 from speed_zero _ _ h.pos] at v
  rw [spoke,spoke,b] at e
  have m : i = j := h.distinct _ (ray_inj v (add_left_cancel e))
  subst j
  exact ⟨rfl,(h.rises g i).injective b⟩

def filled (A : α → ℝ → Plane) (T : α → ℝ) (B : α → ℝ → Plane) (i : α) (s : ℝ) :=
  if s ≤ T i then B i s else A i s

variable {B : α → ℝ → Plane}

theorem Star.filled_cont (h : Star x A D d r T B) (c : Continuous (A i)) :
    Continuous (filled A T B i) :=
  (h.cont i).if_le c continuous_id continuous_const (fun _ e => e.symm ▸ h.join i)

theorem Star.near (h : Star x A D d r T B) (i : α) :
    ∀ᶠ s in 𝓝 (0:ℝ), filled A T B i s = x + s • D i := by
  filter_upwards [h.germ i,gt_mem_nhds (h.short i).1] with s l b
  rw [filled,ite_eq_left (le_of_lt b),l]

theorem Star.unchanged (h : Star x A D d r T B) {s : ℝ} (k : T i ≤ s) :
    filled A T B i s = A i s := by
  unfold filled
  split
  next v => rw [le_antisymm v k,h.join]
  rfl

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
