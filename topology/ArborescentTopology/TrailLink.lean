import ArborescentTopology.BendAll

/-!
# Diagonal segments and their subsegments in an open region
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

def Slant (v : Plane) := v.2 = v.1 ∨ v.2 = -v.1

theorem Slant.scale (h : Slant v) (t : ℝ) : Slant (t • v) := by
  rcases h with k|k <;> simp [Slant,k]

theorem Slant.first (h : Slant v) (k : v ≠ 0) : v.1 ≠ 0 := by
  intro t
  exact k (Prod.ext t (by rcases h with e|e <;> simp [e,t]))

theorem Slant.second (h : Slant v) (k : v ≠ 0) : v.2 ≠ 0 := by
  have t := h.first k
  rcases h with e|e <;> simp [e,t]

def line (x y : Plane) (t : ℝ) := x + t • (y - x)

theorem line_cont (x y) : Continuous (line x y) := by unfold line;fun_prop

theorem line_zero (x y) : line x y 0 = x := by simp [line]

theorem line_one (x y) : line x y 1 = y := by simp [line]

theorem line_sub (x y t) : y - line x y t = (1-t) • (y - x) := by
  rw [line,sub_smul,one_smul,← sub_add_eq_sub_sub]

theorem line_inj (h : x ≠ y) : Function.Injective (line x y) :=
  fun _ _ e => smul_left_injective ℝ (sub_ne_zero.mpr h.symm) (add_left_cancel e)

theorem line_tail (x y s t) : line (line x y s) y t = line x y (s+t*(1-s)) := by
  rw [line.eq_def (line x y s),line_sub,smul_smul,line,line,add_smul,add_assoc]

structure Link (U : Set Plane) (x y : Plane) : Prop where
  slope : Slant (y-x)
  inside : ∀ t ∈ Ioo (0:ℝ) 1, line x y t ∈ U

theorem Link.reverse (h : Link U x y) : Link U y x := by
  have v := h.slope.scale (-1)
  simp only [neg_smul,one_smul,neg_sub] at v
  refine ⟨v,fun t k => ?_⟩
  have a : line y x t = line x y (1-t) := by
    rw [line,line,sub_smul,one_smul,← neg_sub y x,smul_neg]
    abel
  rw [a]
  exact h.inside _ ⟨sub_pos.mpr k.2,sub_lt_self _ k.1⟩

theorem Link.tail (h : Link U x y) (k : s ∈ Ico (0:ℝ) 1) :
    Link U (line x y s) y := by
  refine ⟨by rw [line_sub];exact h.slope.scale _,fun t v => ?_⟩
  rw [line_tail]
  exact h.inside _ ⟨add_pos_of_nonneg_of_pos k.1 (mul_pos v.1 (sub_pos.mpr k.2)),
    by nlinarith [v.2,k.2]⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
