import ArborescentTopology.WingProfile

/-!
# Monotonicity of the second time coordinate along each strand
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

def Rising (f : ℝ → ℝ) := ∀ x y, 0 ≤ x → x < y → x*f y < y*f x

variable {f g : ℝ → ℝ}

theorem Rising.max (a : Rising f) (b : Rising g) : Rising (fun u => max (f u) (g u)) := by
  intro x y h k
  rw [mul_max_of_nonneg _ _ h,mul_max_of_nonneg _ _ (h.trans k.le)]
  exact max_lt ((a _ _ h k).trans_le (le_max_left ..)) ((b _ _ h k).trans_le (le_max_right ..))

theorem Rising.min (a : Rising f) (b : Rising g) : Rising (fun u => min (f u) (g u)) := by
  intro x y h k
  rw [mul_min_of_nonneg _ _ h,mul_min_of_nonneg _ _ (h.trans k.le)]
  exact lt_min ((min_le_left ..).trans_lt (a _ _ h k)) ((min_le_right ..).trans_lt (b _ _ h k))

def Small (f : ℝ → ℝ) := Rising (fun u => 1 + f u) ∧ Rising (fun u => 1 - f u)

theorem Small.max (a : Small f) (b : Small g) : Small (fun u => max (f u) (g u)) := by
  unfold Small
  simp only [← max_add_add_left,← min_sub_sub_left]
  exact ⟨a.1.max b.1,a.2.min b.2⟩

theorem Small.min (a : Small f) (b : Small g) : Small (fun u => min (f u) (g u)) := by
  unfold Small
  simp only [← min_add_add_left,← max_sub_sub_left]
  exact ⟨a.1.min b.1,a.2.max b.2⟩

theorem small_wave (i) : Small (wave i) := by
  have a : Small (fun x => -x) := by constructor <;> intro x y _ k <;> nlinarith
  have b : Small (fun x => x) := by constructor <;> intro x y _ k <;> nlinarith
  have c : Small (fun x => (1-10*x)/8) := by constructor <;> intro x y _ k <;> nlinarith
  have d : Small (fun x => (1-5*x)/3) := by constructor <;> intro x y _ k <;> nlinarith
  have e : Small (fun x => x-1/10) := by constructor <;> intro x y _ k <;> nlinarith
  cases i
  · exact a.max (b.min c)
  exact a.max (d.min (a.max e))

theorem small_min (i) :
    Rising (fun x => 1 + min 0 (offset i x)) ∧
    Rising (fun x => 1 + min 0 (offset i (-x))) := by
  have a : Rising fun _ => 1 := fun _ _ _ l => by simpa
  have u := small_wave i
  constructor
  · intro x y j k
    simp only [offset,ite_eq_left j,ite_eq_left (j.trans k.le),← min_add_add_left,
      add_zero]
    exact (a.min u.1) x y j k
  intro x y j k
  simp only [offset_neg]
  simp only [offset,ite_eq_left j,ite_eq_left (j.trans k.le),← min_add_add_left,
    add_zero,← sub_eq_add_neg]
  exact (a.min u.2) x y j k

theorem clock_order (i) : StrictMonoOn (clock i) Domain := by
  intro x hx y hy k
  rw [clock,clock,div_lt_div_iff₀ (denom_pos i hx) (denom_pos i hy)]
  rcases le_total 0 x with h|h
  · rw [denom,denom,abs_of_nonneg h,abs_of_nonneg (h.trans k.le)]
    nlinarith [(small_min i).1 x y h k]
  rcases le_total y 0 with l|l
  · have u := (small_min i).2 (-y) (-x) (neg_nonneg.mpr l) (neg_lt_neg k)
    simp only [neg_neg] at u
    rw [denom,denom,abs_of_nonpos h,abs_of_nonpos l]
    nlinarith
  rcases h.eq_or_lt with rfl|v
  · rw [zero_mul]
    exact mul_pos k (denom_pos i hx)
  exact lt_of_lt_of_le (mul_neg_of_neg_of_pos v (denom_pos i hy))
    (mul_nonneg l (denom_pos i hx).le)

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
