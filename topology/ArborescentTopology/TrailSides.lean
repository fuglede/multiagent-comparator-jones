import ArborescentTopology.TrailRegion

/-!
# Identify the side of each endpoint facing into the subarc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

open Bend Flatten

variable {F G : Angle → Space} {n : ℕ} {m : Visit n → Angle} {o : Fin n → Bool}

theorem left_test (h : a < b) (k : b < a+2) :
    ∀ᶠ u in 𝓝 (0:ℝ), phase (a+u) ∈ sector a b ↔ 0 < u := by
  filter_upwards [Ioo_mem_nhds (show b-2-a < 0 by linarith) (sub_pos.mpr h)] with u l
  constructor
  · rintro ⟨t,i,e⟩
    have g : a+u ∈ Ioc (b-2) (b-2+2) := ⟨by linarith [l.1],by linarith [l.2]⟩
    have v : t ∈ Ioc (b-2) (b-2+2) := ⟨by linarith [i.1],by linarith [i.2]⟩
    have j := (AddCircle.coe_eq_coe_iff_of_mem_Ioc v g).mp e
    linarith [i.1]
  exact fun v => ⟨_,⟨lt_add_of_pos_right _ v,by linarith [l.2]⟩,rfl⟩

theorem right_test (h : a < b) (k : b < a+2) :
    ∀ᶠ u in 𝓝 (0:ℝ), phase (b+u) ∈ sector a b ↔ u < 0 := by
  filter_upwards [Ioo_mem_nhds (sub_neg.mpr h) (sub_pos.mpr k)] with u l
  constructor
  · rintro ⟨t,i,e⟩
    have g : b+u ∈ Ico a (a+2) := ⟨by linarith [l.1],by linarith [l.2]⟩
    have v : t ∈ Ico a (a+2) := ⟨i.1.le,i.2.trans k⟩
    have j := (AddCircle.coe_eq_coe_iff_of_mem_Ico v g).mp e
    linarith [i.2]
  exact fun v => ⟨_,⟨by linarith [l.1],add_lt_of_neg_right _ v⟩,rfl⟩

theorem from_phase {P : Angle → Prop}
    (h : ∀ᶠ u : ℝ in 𝓝 0, P (phase (t+u))) : ∀ᶠ z in 𝓝 (phase t), P z := by
  have v := (phase_quotient.isOpenMap.comp (Homeomorph.addLeft t).isOpenMap).image_mem_nhds
    (show {u : ℝ | P (phase (t+u))} ∈ 𝓝 0 from h)
  change _ ∈ 𝓝 (phase (t+0)) at v
  rw [add_zero] at v
  exact mem_of_superset v (by rintro _ ⟨_,i,rfl⟩;exact i)

theorem Edge.left (p : Edge F m o a b v w) :
    ∀ᶠ z in 𝓝 (phase a), z ∈ sector a b ↔ 0 < dot v (front F z - trace F a) := by
  apply from_phase
  filter_upwards [left_test p.length p.short,p.start] with u j l
  change front F (phase (a+u)) = trace F a + u • v at l
  rw [l,add_sub_cancel_left,dot_scale,mul_pos_iff_of_pos_right (dot_self p.first),j]

theorem Edge.right (p : Edge F m o a b v w) :
    ∀ᶠ z in 𝓝 (phase b), z ∈ sector a b ↔ 0 < dot (-w) (front F z - trace F b) := by
  apply from_phase
  filter_upwards [right_test p.length p.short,p.finish] with u j l
  change front F (phase (b+u)) = trace F b + u • w at l
  rw [l,add_sub_cancel_left,dot_scale,show dot (-w) w = -dot w w by simp [dot,add_comm],
    ← neg_mul_eq_mul_neg,← neg_mul,mul_pos_iff_of_pos_right (dot_self p.last),neg_pos,j]

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
