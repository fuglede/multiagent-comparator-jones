import ArborescentTopology.BendRadius

/-!
# Cut off angular motion near the meeting point of a pair of strands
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

variable {q : I → Angle} {l : I → ℝ}

def stop (t : I) (a r : ℝ) : I := t * projIcc 0 1 zero_le_one (a/r)

theorem stop_self (t) (h : 0 < r) : stop t r r = t := by
  rw [stop, div_self h.ne',projIcc_of_right_le _ le_rfl]
  exact mul_one _

theorem stop_short (h : l 1 = 0) (t : I) (r) : stop t (l t) r ≠ 1 := by
  by_cases k : t = 1
  · rw [k,h,stop,zero_div,projIcc_of_le_left _ le_rfl]
    exact (show (1:I) * 0 ≠ 1 by simp)
  exact (unitInterval.mul_le_left.trans_lt (lt_of_le_of_ne (show t ≤ 1 from t.prop.2) k)).ne

def spin (l : I → ℝ) (q : I → Angle) (t : I) (x : Plane) :=
  Winding.ray (SumBall.norm x) (arg x + q (stop t (l t) (SumBall.norm x)))

theorem spin_zero (l q t) : spin l q t 0 = 0 := by rw [spin,radius_zero,origin]

theorem spin_inv (l q t x) : spin l (-q) t (spin l q t x) = x := by
  by_cases k : x = 0
  · rw [k,spin_zero,spin_zero]
  have v := norm_pos k
  unfold spin
  rw [ray_norm v,arg_ray v,Pi.neg_apply,add_neg_cancel_right,polar]

theorem spin_cont (c : Continuous l) (h : l 1 = 0)
    (d : ∀ t, t ≠ 1 → ContinuousAt q t) :
    Continuous (fun z : I × Plane => spin l q z.1 z.2) := by
  refine polar_cont (a := fun z : I × Plane =>
      arg z.2 + q (stop z.1 (l z.1) (SumBall.norm z.2)))
    (radius_cont.comp continuous_snd) (fun _ => SumBall.norm_nonneg _) ?_
  intro z k
  have v : z.2 ≠ 0 := by
    intro e
    simp [e,radius_zero] at k
  have a : ContinuousAt (fun y : I × Plane =>
      stop y.1 (l y.1) (SumBall.norm y.2)) z :=
    continuousAt_fst.mul (continuous_projIcc.continuousAt.comp
      (f := fun y : I × Plane => l y.1 / SumBall.norm y.2)
      ((c.comp continuous_fst).continuousAt.div
        (radius_cont.comp continuous_snd).continuousAt k.ne'))
  exact ((arg_cont v).comp continuousAt_snd).add ((d _ (stop_short h _ _)).comp
    (f := fun y : I × Plane => stop y.1 (l y.1) (SumBall.norm y.2)) a)

def motion {X : Type} [TopologicalSpace X] (f g : I → X → X)
    (c : Continuous (fun z : I × X => f z.1 z.2))
    (d : Continuous (fun z : I × X => g z.1 z.2))
    (p : ∀ t x, g t (f t x) = x) (q : ∀ t x, f t (g t x) = x) : Isotopy X where
  atTime t := {
    toFun := f t
    invFun := g t
    left_inv := p t
    right_inv := q t
    continuous_toFun := c.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := d.comp (continuous_const.prodMk continuous_id)
  }
  forward := c
  backward := d

def rotation (c : Continuous l) (h : l 1 = 0)
    (d : ∀ t, t ≠ 1 → ContinuousAt q t) : Isotopy Plane :=
  motion (spin l q) (spin l (-q)) (spin_cont c h d)
    (spin_cont c h (fun t k => (d t k).neg)) (spin_inv l q)
    (by simpa only [neg_neg] using spin_inv l (-q))

def radial {u : I → ℝ} (c : Continuous l) (d : Continuous u)
    (p : ∀ t, Compatible (l t) (u t)) : Isotopy Plane :=
  motion (fun t => resize (l t) (u t)) (fun t => resize (u t) (l t))
    (resize_cont p c d) (resize_cont (fun t => (p t).symm) d c)
    (fun t => resize_inv (p t)) (fun t => resize_inv (p t).symm)

end Bend

end Jones.Arborescent.Pillow.Geometry.Screen
