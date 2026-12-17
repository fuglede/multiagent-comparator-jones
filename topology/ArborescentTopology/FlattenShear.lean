import ArborescentTopology.FlattenGap

/-!
# A monotone shear in the fourth coordinate
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Flatten

variable {K L : Set RoundThree} {n : ℕ} {a b d : ℝ} {x y : Four} {u : Space}

theorem corr_cont (k : 0 < a) : Continuous (corr a) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases m : x.1.2 = 0
  · rw [ContinuousAt,show corr a x = 0 by simp [corr,m]]
    have h : Continuous (fun q : Four => |q.1.2| / (2*a)) := by fun_prop
    have v := h.tendsto x
    simp only [m,abs_zero,zero_div] at v
    exact squeeze_zero (fun q => (corr_bound k q).1) (fun q => (corr_bound k q).2) v
  have := denom_cont
  unfold corr
  fun_prop (disch := exact (denom_bound k m).ne')

theorem corr_mono (k : 0 < a) (u : Space) (h : b ≤ d) :
    corr a (u,b) ≤ corr a (u,d) := by
  by_cases v : u.2 = 0
  · simp [corr,v]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (denom_bound (x:=(u,d)) k v)
    (mul_le_mul_of_nonneg_left (max_le_max (denom_le u h) le_rfl) (by norm_num))

def adjust (a : ℝ) (t : I) (x : Four) : Four := (x.1,x.2 + t * corr a x)

theorem adjust_cont (k : 0 < a) : Continuous (Function.uncurry (adjust a)) := by
  have := corr_cont k
  unfold Function.uncurry adjust
  fun_prop

theorem adjust_change (k : 0 < a) (t : I) : Change (adjust a t) := by
  refine ⟨?_,?_,?_⟩
  · intro l h x
    refine Prod.ext rfl ?_
    change l*x.2 + t.val*corr a (dilate l x) = l * (x.2+t.val*corr a x)
    rw [corr_scale _ h]
    ring
  · rintro ⟨p,x⟩ ⟨q,y⟩ e
    have h : p = q := congrArg Prod.fst e
    subst q
    have l : StrictMono (fun x => x+t.val * corr a (p,x)) :=
      fun x y g => add_lt_add_of_lt_of_le g
        (mul_le_mul_of_nonneg_left (corr_mono k p g.le) t.prop.1)
    exact Prod.ext rfl (l.injective (congrArg Prod.snd e))
  rintro ⟨u,x⟩
  let v (s : ℝ) := s + t.val * corr a (u,s)
  have w : Continuous v :=
    continuous_id.add (continuous_const.mul
      ((corr_cont k).comp (continuous_const.prodMk continuous_id)))
  let y := x - t.val * (|u.2|/(2*a))
  have b : v y ≤ x := by
    exact (add_le_add_right (mul_le_mul_of_nonneg_left
      (corr_bound k (u,y)).2 t.prop.1) y).trans_eq (sub_add_cancel _ _)
  have d : x ≤ v x := le_add_of_nonneg_right (mul_nonneg t.prop.1 (corr_bound k _).1)
  obtain ⟨s,h⟩ := intermediate_value_univ y x w (show x ∈ Icc (v y) (v x) from ⟨b,d⟩)
  exact ⟨(u,s),Prod.ext rfl h⟩

end Flatten

end Jones.Arborescent.Pillow.Geometry.Screen
