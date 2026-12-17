import ArborescentTopology.NormalPull

/-!
# A small meridian in the inverse coordinates has zero longitudinal degree
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

variable {U : Set Normal} {e : Angle ≃ₜ Angle} {f : Normal → Normal}

open Winding

variable {a b d m n : ℤ} {w : Torus → Angle} {v : Normal}

structure TestCircle (f : Normal → Normal) (r : ℝ) (l : Angle → Normal) : Prop where
  cont : Continuous l
  small : ∀ z, l z ∈ insideDisk r
  zero : SameClass (Prod.fst ∘ l) (timesAngle 0)
  reads : bearing ∘ f ∘ l = id

theorem inverse_circle {g : Normal → Normal} (h : Transition U e g) (o : IsOpen U)
    (j : ∀ z ∈ U, f (g z) = z) (k : 0 < r) :
    ∃ l, TestCircle f r l := by
  let V := {z ∈ U | radius (g z) < r}
  have a : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro z w
    change U ∩ {y | radius (g y) < r} ∈ 𝓝 z
    refine inter_mem (o.mem_nhds w.1) ?_
    exact (radius_cont.continuousAt.comp (h.cont.continuousAt (o.mem_nhds w.1))) (gt_mem_nhds w.2)
  have t (z) : core z ∈ V :=
    ⟨h.contains _,by rw [h.fixes,radius_zero];exact k⟩
  obtain ⟨s,b,m⟩ := small_torus a t
  have n : Contains U s := fun i d z => (m i d z).1
  let u := fun z : Angle => ((0:Angle),z)
  have c : Continuous u := continuous_const.prodMk continuous_id
  have p := h.core_class n b
  refine ⟨g ∘ shell s ∘ u,⟨h.cont.comp_continuous ((shell_at _).comp c)
    (fun z => (n.maps b (mem_univ (u z))).1),fun z => ?_,
    (p.pre c).trans (class_constant (e 0)),?_⟩⟩
  · have w := m.maps b (mem_univ (u z))
    exact ⟨radius_pos (h.off ⟨w.1.1,w.2⟩),w.1.2.le⟩
  funext z
  simp only [Function.comp_apply,j _ (n.maps b (mem_univ (u z))).1,bearing_shell b]
  rfl

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
