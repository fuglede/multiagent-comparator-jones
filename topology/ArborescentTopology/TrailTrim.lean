import ArborescentTopology.TrailAppend

/-!
# Erase loops by taking the last intersection on the added segment
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Trail

variable {x y z v w : Plane} {a b d l r s t u : ℝ} {f g : ℝ → Plane} {U V : Set Plane}

theorem Route.last (p : Route U f l) (h : y ∉ f '' Icc 0 l) :
    ∃ r ∈ Ico (0:ℝ) 1, ∃ t ∈ Icc 0 l, f t = line (f l) y r ∧ Clean f t y := by
  let S := Icc (0:ℝ) 1 ∩ (line (f l) y ⁻¹' (f '' Icc 0 l))
  have c : IsCompact S := isCompact_Icc.inter_right
    ((isCompact_Icc.image p.cont).isClosed.preimage (line_cont _ _))
  have e : (0:ℝ) ∈ S := ⟨⟨le_rfl,zero_le_one⟩,l,⟨p.length,le_rfl⟩,(line_zero _ _).symm⟩
  obtain ⟨r,⟨k,t,g,b⟩,v⟩ := c.exists_isMaxOn ⟨0,e⟩ continuousOn_id
  have a : r < 1 := k.2.lt_of_ne (by rintro rfl;exact h ⟨_,g,b.trans (line_one _ _)⟩)
  refine ⟨r,⟨k.1,a⟩,t,g,b,fun s u q => ?_⟩
  rw [b,line_tail] at q
  have w : r < r + s*(1-r) := lt_add_of_pos_right _ (mul_pos u.1 (sub_pos.mpr a))
  have m : r + s*(1-r) ∈ S := ⟨⟨k.1.trans w.le,by nlinarith [u.2,a]⟩,
    image_mono (Icc_subset_Icc_right g.2) q⟩
  exact w.not_ge (v m)

theorem Reaches.step (p : Reaches U x y) (h : y ∈ U) (t : Link U y z) :
    Reaches U x z := by
  obtain ⟨f,l,c,rfl,rfl⟩ := p
  by_cases k : z ∈ f '' Icc 0 l
  · obtain ⟨u,b,rfl⟩ := k
    exact ⟨_,_,c.prefix b,rfl,rfl⟩
  obtain ⟨r,a,u,b,g,q⟩ := c.last k
  have e : f u ∈ U := by
    rw [g]
    rcases a.1.eq_or_lt with rfl|v
    · rwa [line_zero]
    exact t.inside _ ⟨v,a.2⟩
  have v := (c.prefix b).append e (by rw [g];exact t.tail a) q
  exact ⟨_,_,v,join_first _ _ b.1,by
    rw [join_last _ _ (by linarith : u ≤ u+1),add_sub_cancel_left,line_one]⟩

theorem Link.reaches (h : Link U x y) : Reaches U x y := by
  by_cases k : x = y
  · rw [k];exact stationary _ _
  refine ⟨line x y,1,⟨zero_le_one,line_cont _ _,(line_inj k).injOn,
    fun _ e => h.inside _ e,?_,?_⟩,line_zero _ _,line_one _ _⟩ <;>
    exact fun _ _ => ⟨_,h.slope,sub_ne_zero.mpr (Ne.symm k),
      Eventually.of_forall fun _ => by rw [line,line,add_smul,add_assoc]⟩

end Trail

end Jones.Arborescent.Pillow.Geometry.Screen
