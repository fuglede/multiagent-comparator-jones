import ArborescentTopology.RectifySquare

/-!
# The scaled displacement is single valued across the square seams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Sampling.Cabling
open scoped Classical

namespace Rectify

variable {e h : Torus ≃ₜ Torus} {f g : Torus → Torus} {A B : M}

variable {H K : Plane ≃ₜ Plane} {x y : Plane} {t : I}

theorem scale_inside (h : x ∈ core) (k : 0 < t.val) : t.val • x ∈ inside t := by
  have a {u : ℝ} (p : u ∈ Ioo (0:ℝ) 2) : t.val*u ∈ Ioo 0 (2*t.val) :=
    ⟨mul_pos k p.1,(mul_lt_mul_of_pos_left p.2 k).trans_eq (mul_comm _ _)⟩
  exact ⟨a h.1,a h.2⟩

theorem unscale (h : x ∈ inside t) : ∃ y ∈ core, t.val • y = x := by
  have k : 0 < t.val := by linarith [h.1.1,h.1.2]
  have v {r : ℝ} (p : r ∈ Ioo 0 (2*t.val)) : r/t.val ∈ Ioo (0:ℝ) 2 :=
    ⟨div_pos p.1 k,(div_lt_iff₀ k).mpr p.2⟩
  exact ⟨(x.1/t.val,x.2/t.val),⟨v h.1,v h.2⟩,
    Prod.ext (mul_div_cancel₀ _ k.ne') (mul_div_cancel₀ _ k.ne')⟩

theorem core_cell (h : x ∈ core) : x ∈ cell :=
  ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩

def correction (H : Plane ≃ₜ Plane) (t : I) (x : Plane) := t.val • (H x - x)

theorem correction_zero (p : Framed H) (h : x ∈ cell)
    (k : (t,wrap (t.val • x)) ∈ fixedPart) : correction H t x = 0 := by
  rcases t.prop.1.eq_or_lt with r|r
  · rw [correction,← r,zero_smul]
  have b : x ∉ core := fun j => k ⟨_,scale_inside j r,rfl⟩
  rw [correction,p.edge h b,sub_self,smul_zero]

theorem correction_match (p : Framed H) (h : x ∈ cell) (k : y ∈ cell)
    (e : wrap (t.val • x) = wrap (t.val • y)) : correction H t x = correction H t y := by
  by_cases a : wrap (t.val • x) ∈ patchAt t
  · obtain ⟨u,l,w⟩ := a
    have r : 0 < t.val := by linarith [l.1.1,l.1.2]
    have j := inside_eq l (shrink_mem h t) w
    have b := inside_eq l (shrink_mem k t) (w.trans e)
    have m : x = y := smul_right_injective Plane r.ne' (j.symm.trans b)
    rw [m]
  rw [correction_zero p h a,correction_zero p k (show wrap (t.val • y) ∉ patchAt t from
    e ▸ a)]

end Rectify

end Jones.Arborescent.Pillow.Geometry.Screen
