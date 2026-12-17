import ArborescentTopology.BendSize

/-!
# Joint continuity of radial changes even where the prescribed lengths vanish
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding Flatten
open scoped Classical

namespace Bend

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {s : Fin n → Bool}

variable {x y : Plane} {a b r : ℝ} {f g : I → Plane} {t : I}

theorem radius_cont : Continuous SumBall.norm := by unfold SumBall.norm;fun_prop

theorem radius_zero : SumBall.norm 0 = 0 := by simp [SumBall.norm]

theorem origin (u) : ray 0 u = 0 := by ext <;> simp [Winding.ray]

theorem polar (x) : ray (SumBall.norm x) (arg x) = x := by
  by_cases k : x = 0
  · rw [k,radius_zero,origin]
  exact ExitOrder.recover k

theorem cart_bound (h : 0 ≤ r) (u) : ‖ray r u‖ ≤ 2*r := by
  rcases h.eq_or_lt with rfl|v
  · simp [origin]
  have e := ray_norm v u
  unfold SumBall.norm at e
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  exact max_le (by linarith [abs_nonneg (ray r u).2]) (by linarith [abs_nonneg (ray r u).1,abs_nonneg (ray r u).2])

theorem polar_cont {X : Type} [TopologicalSpace X] {r : X → ℝ} {a : X → Angle}
    (c : Continuous r) (h : ∀ z, 0 ≤ r z) (d : ∀ z, 0 < r z → ContinuousAt a z) :
    Continuous (fun z => ray (r z) (a z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rcases (h z).eq_or_lt with w|w
  · have l : Tendsto (fun x => 2*r x) (𝓝 z) (𝓝 (2*r z)) := tendsto_const_nhds.mul (c.tendsto z)
    unfold ContinuousAt
    dsimp only
    rw [← w,mul_zero] at l
    rw [← w,origin,tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    exact squeeze_zero (fun _ => _root_.norm_nonneg _) (fun _ => cart_bound (h _) _) l
  exact ray_cont.continuousAt.comp (f := fun y => (r y,a y)) (c.continuousAt.prodMk_nhds (d _ w))

def resize (a b : ℝ) (x : Plane) := ray (size a b (SumBall.norm x)) (arg x)

theorem resize_inv (p : Compatible a b) (x) : resize b a (resize a b x) = x := by
  by_cases k : x = 0
  · simp only [resize,k,radius_zero,size_zero p,size_zero p.symm,origin]
  have v := size_pos p (norm_pos k)
  unfold resize
  rw [ray_norm v,arg_ray v,size_inv p (SumBall.norm_nonneg _),polar]

theorem resize_cont {a b : I → ℝ} (p : ∀ t, Compatible (a t) (b t))
    (c : Continuous a) (d : Continuous b) :
    Continuous (fun z : I × Plane => resize (a z.1) (b z.1) z.2) := by
  refine polar_cont (size_cont (c.comp continuous_fst) (d.comp continuous_fst)
    (radius_cont.comp continuous_snd) (fun z => p z.1) (fun _ => SumBall.norm_nonneg _))
    (fun z => size_nonneg (p z.1) (SumBall.norm_nonneg _)) ?_
  intro z k
  apply ContinuousAt.comp (arg_cont _) continuousAt_snd
  intro e
  simp only [e,radius_zero,size_zero (p _),lt_self_iff_false] at k

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
