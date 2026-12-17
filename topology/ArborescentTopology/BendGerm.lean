import ArborescentTopology.BendFibers

/-!
# Prescribed straight germs and unchanged neighborhoods of other visits
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

open ExitOrder

variable {α : Type} {z : α → Angle} {o : α → Bool} {x : Plane}
    {d r u v : ℝ} {a : Angle} {i j : α} {b c : Bool}

variable {D : α × Bool → Plane} {T : α × Bool → ℝ} {B : α × Bool → ℝ → Plane}

def LinearAt (F : Angle → Space) (a : Angle) (x : Plane) :=
  ∀ᶠ u : ℝ in 𝓝 0, (F (a + phase u)).1 = (F a).1 + u • x

def Unchanged (F G : Angle → Space) (a : Angle) :=
  ∀ᶠ u : ℝ in 𝓝 0, G (a + phase u) = F (a + phase u)

theorem Unchanged.at_center (h : Unchanged F G a) : G a = F a := by
  simpa [show phase 0 = 0 from rfl] using h.self_of_nhds

theorem Unchanged.linear (h : Unchanged F G a) (l : LinearAt F a x) : LinearAt G a x := by
  filter_upwards [h,l] with u k p
  rw [k,h.at_center,p]

theorem Insertion.straight (p : Insertion F G z x D d r T B) (w : Windows z m d)
    (i) (y : Plane) (l : ∀ b, D (i,b) = sign b • y) : LinearAt G (z i) y := by
  have g : (G (z i)).1 = x := by
    have e := p.zero (i,true)
    simpa [branch,point_zero,p.center] using (congrArg Prod.fst e)
  have f : ∀ᶠ u : ℝ in 𝓝 0, ∀ b,
      filled (ExitOrder.along F z) T B (i,b) |u| = x + |u| • D (i,b) := by
    refine eventually_all.mpr fun b => ?_
    have h : Tendsto (fun u : ℝ => |u|) (𝓝 0) (𝓝 0) := by
      simpa using continuous_id.abs.tendsto (0:ℝ)
    exact h.eventually (p.star.near _)
  filter_upwards [f,Icc_mem_nhds (neg_lt_zero.mpr w.pos) w.pos] with u t k
  obtain ⟨b,h⟩ := sides u
  have m := p.arms (i,b) |u| ⟨abs_nonneg _,abs_le.mpr k⟩
  rw [t,l,smul_smul,mul_comm _ (sign b),h,branch,ExitOrder.point] at m
  simpa [h,g] using m

theorem Insertion.other (p : Insertion F G z x D d r T B) (w : Windows z m d)
    (k) (l : m k ∉ range z) : Unchanged F G (m k) := by
  have h : m k ∈ outside z d :=
    fun i u y e => l ⟨i,w.clear i k u y.le e⟩
  have v := p.clear _ h
  rw [← p.mark w] at v
  have c : Continuous (fun t : ℝ => SumBall.norm ((G (m k + phase t)).1 - x)) :=
    radius_cont.comp ((p.cont.fst.comp (continuous_const.add
      phase_quotient.continuous)).sub continuous_const)
  have t := c.tendsto 0
  simp only [show phase 0 = 0 from rfl,add_zero] at t
  filter_upwards [t.eventually (eventually_gt_nhds v)] with u y
  exact p.exterior (fun k => y.not_ge k.2)

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
