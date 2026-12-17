import ArborescentTopology.ExitSpeed

/-!
# Drawing new radial arms with straight initial germs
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

def time (D : α → Plane) (r : ℝ) (T : α → ℝ) (i : α) :=
  speed (SumBall.norm (D i)) r (T i)

def spoke (x : Plane) (D : α → Plane) (r : ℝ) (T : α → ℝ) (W : α → I → Angle)
    (i : α) (s : ℝ) :=
  x + Winding.ray (time D r T i s) (W i (delay r (time D r T i s)))

variable (h : Exits x A (arg ∘ D) d r T W)

include h

theorem Exits.spoke_cont (i) : Continuous (spoke x D r T W i) := by
  have b : Continuous (time D r T i) := speed_cont _ _ _
  exact continuous_const.add (ray_cont.comp
    (b.prodMk ((h.cont i).comp ((delay_cont r).comp b))))

theorem Exits.initial (g : D i ≠ 0) :
    ∀ᶠ s in 𝓝 (0:ℝ), spoke x D r T W i s = x + s • D i := by
  have p := (speed_cont (SumBall.norm (D i)) r (T i)).tendsto 0
  rw [speed_zero _ _ h.pos] at p
  filter_upwards [p.eventually (delay_near h.pos),speed_initial (SumBall.norm (D i))
    (T i) h.pos] with s l k
  rw [spoke,time,l,h.start,Function.comp_apply,k]
  have e : Winding.ray (s * SumBall.norm (D i)) (arg (D i)) =
      s • Winding.ray (SumBall.norm (D i)) (arg (D i)) := by ext <;> simp [Winding.ray,mul_assoc]
  rw [e,recover g]

theorem Exits.spoke_zero (i) : spoke x D r T W i 0 = x := by
  rw [spoke,time,speed_zero _ _ h.pos]
  simp [Winding.ray]

theorem Exits.spoke_end (i) : spoke x D r T W i (T i) = A i (T i) := by
  rw [spoke,time,speed_final _ _ (h.last i).inside.1,delay_final h.pos,(h.last i).endpt]
  rfl

theorem Exits.rises (g : ∀ i, D i ≠ 0) (i) : StrictMono (time D r T i) :=
  speed_rises (norm_pos (g i)) h.pos (h.last i).inside.1

theorem Exits.radius (g : ∀ i, D i ≠ 0) (p : 0 < s) (i) :
    SumBall.norm (spoke x D r T W i s - x) = time D r T i s := by
  have k := h.rises g i p
  rw [show time D r T i 0 = 0 from speed_zero _ _ h.pos] at k
  rw [spoke,add_sub_cancel_left,ray_norm k]

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
