import ArborescentTopology.ExitRadials

/-!
# A strictly increasing radial parameter with prescribed initial speed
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

def speed (a r t s : ℝ) :=
  max (2*r*(s/t)-r) (min (s*a) (r*(s/t+1)/2))

theorem speed_cont (a r t) : Continuous (speed a r t) := by unfold speed;fun_prop

theorem speed_initial (a t : ℝ) (k : 0 < r) :
    ∀ᶠ s in 𝓝 (0:ℝ), speed a r t s = s*a := by
  have b : Continuous (fun s : ℝ => 2*r*(s/t)-r) := by fun_prop
  have c : Continuous (fun s : ℝ => s*a) := by fun_prop
  have d : Continuous (fun s : ℝ => r*(s/t+1)/2) := by fun_prop
  filter_upwards [(b.tendsto 0).eventually_lt (c.tendsto 0) (by simpa using k),
    (c.tendsto 0).eventually_lt (d.tendsto 0) (by simpa using half_pos k)] with s h l
  exact (congrArg (max _) (min_eq_left l.le)).trans (max_eq_right h.le)

theorem speed_zero (a t) (k : 0 < r) : speed a r t 0 = 0 :=
  (speed_initial a t k).self_of_nhds.trans (zero_mul _)

theorem speed_final (a r) (h : 0 < t) : speed a r t t = r := by
  rw [speed,div_self h.ne',show 2*r*1-r=r by ring,show r*(1+1)/2=r by ring]
  exact max_eq_left (min_le_right _ _)

theorem speed_rises (p : 0 < a) (k : 0 < r) (h : 0 < t) :
    StrictMono (speed a r t) := by
  intro i j e
  have b := div_lt_div_of_pos_right e h
  have x := sub_lt_sub_right (mul_lt_mul_of_pos_left b (by positivity : 0 < 2*r)) r
  have y := mul_lt_mul_of_pos_right e p
  have z := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (add_lt_add_left b 1) k)
    (show (0:ℝ) < 2 by norm_num)
  exact max_lt (lt_max_of_lt_left x) (lt_max_of_lt_right
    (lt_min (min_lt_of_left_lt y) (min_lt_of_right_lt z)))

def delay (r s : ℝ) : I := projIcc 0 1 zero_le_one (2*s/r-1)

theorem delay_cont (r) : Continuous (delay r) := by unfold delay;fun_prop

theorem delay_near (k : 0 < r) : ∀ᶠ s in 𝓝 (0:ℝ), delay r s = 0 := by
  filter_upwards [gt_mem_nhds (half_pos k)] with s h
  exact projIcc_of_le_left _ (sub_nonpos.mpr ((div_le_iff₀ k).mpr (by change s < _ at h;linarith)))

theorem delay_final (k : 0 < r) : delay r r = 1 :=
  projIcc_of_right_le _ (by rw [mul_div_cancel_right₀ _ k.ne'];norm_num)

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
