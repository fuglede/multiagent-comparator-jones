import ArborescentTopology.ProjectionSharp

/-!
# Moving a point of a page inside a prescribed open disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

def tent (r : ℝ) (a x : Plane) := max (r - dist x a) 0 / r

variable {r : ℝ} {a b x y : Plane}

theorem tent_range (k : 0 < r) (a x : Plane) :
    tent r a x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (le_max_right _ _) k.le,(div_le_one k).mpr
    (max_le (sub_le_self _ dist_nonneg) k.le)⟩

theorem tent_small (k : 0 < r) (a x y : Plane) :
    |tent r a x - tent r a y| ≤ dist x y / r := by
  rw [tent,tent,← sub_div,abs_div,abs_of_pos k]
  apply div_le_div_of_nonneg_right _ k.le
  refine (abs_max_sub_max_le_abs ..).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact abs_dist_sub_le ..

def bump (r : ℝ) (a b x : Plane) := x + tent r a x • (b - a)

theorem bump_out (h : r ≤ dist x a) : bump r a b x = x := by
  simp [bump,tent,max_eq_right (sub_nonpos.mpr h)]

theorem bump_at (k : 0 < r) (a b : Plane) : bump r a b a = b := by
  simp [bump,tent,max_eq_left k.le,div_self k.ne']

theorem bump_bijective (h : dist b a < r) : Function.Bijective (bump r a b) := by
  have k := lt_of_le_of_lt dist_nonneg h
  constructor
  · intro x y e
    by_contra v
    have d : x - y = (tent r a y - tent r a x) • (b - a) := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm _ y];exact e)
    have g := mul_le_mul_of_nonneg_right (tent_small k a y x) (dist_nonneg (x := b) (y := a))
    have w := mul_lt_mul_of_pos_left h (div_pos (dist_pos.mpr (Ne.symm v)) k)
    rw [div_mul_cancel₀ _ k.ne',dist_comm y x] at w
    have j : dist x y = |tent r a y - tent r a x| * dist b a := by
      rw [dist_eq_norm,d,norm_smul,Real.norm_eq_abs,dist_eq_norm]
    rw [dist_comm y x] at g
    linarith
  intro y
  let f (t : ℝ) := t - tent r a (y - t • (b - a))
  have c : Continuous f := by unfold f tent;fun_prop
  have m : (0:ℝ) ∈ Set.Icc (f 0) (f 1) :=
    ⟨sub_nonpos.mpr (tent_range k _ _).1,sub_nonneg.mpr (tent_range k _ _).2⟩
  obtain ⟨t,_,e⟩ := intermediate_value_Icc zero_le_one c.continuousOn m
  refine ⟨y - t • (b - a),?_⟩
  rw [bump,← sub_eq_zero.mp e,sub_add_cancel]

theorem bump_in (h : dist b a < r) (u : dist x a < r) :
    dist (bump r a b x) a < r := by
  by_contra! e
  have m := (bump_bijective h).1 (bump_out (b := b) e)
  exact u.not_ge (by rwa [m] at e)

end Jones.Arborescent.Pillow.Geometry.Weave
