import ArborescentTopology.TileProjection

/-!
# A planar coordinate chart through the two lifted crossing arcs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Patch (track half)

attribute [local irreducible] Ball.pt wedge slice track

def band (y : ℝ) := max (2 - |y|/4) 1 / 12

theorem band_pos (y : ℝ) : 0 < band y :=
  div_pos (lt_of_lt_of_le zero_lt_one (le_max_right ..)) (by norm_num)

def localPlane : Plane ≃ₜ Plane where
  toFun p := (p.1 * band p.2, p.2/12)
  invFun p := (p.1 / band (12*p.2), 12*p.2)
  left_inv p := by
    have e : 12 * (p.2/12) = p.2 := by ring
    dsimp only
    rw [e, mul_div_cancel_right₀ _ (band_pos _).ne']
  right_inv p := by
    dsimp only
    rw [div_mul_cancel₀ _ (band_pos _).ne', show 12 * p.2 / 12 = p.2 by ring]
  continuous_toFun := by unfold band; fun_prop
  continuous_invFun := by
    have c : Continuous (fun p : Plane => band (12*p.2)) := by unfold band; fun_prop
    exact (continuous_fst.div c (fun _ => (band_pos _).ne')).prodMk
      (continuous_const.mul continuous_snd)

def middle (t : I) : I :=
  ⟨1/2 + (2*(t:ℝ)-1)/8, by constructor <;> linarith [t.prop.1, t.prop.2]⟩

theorem middle_half : middle half = half := Subtype.ext (by norm_num [middle, half])

theorem middle_xy (i b : Bool) (t : I) :
    xy (thread i b (middle t)) = localPlane (diagonal b t) := by
  let u := 2*(t:ℝ)-1
  have a : |u| ≤ 1 := abs_le.mpr ⟨by unfold u; linarith [t.prop.1],
    by unfold u; linarith [t.prop.2]⟩
  have e : 2*(middle t : ℝ)-1 = u/4 := by unfold u middle; dsimp; ring
  have d : distAt (middle t) = |u|/4 := by
    rw [distAt, abs_sub_comm, e, abs_div, abs_of_pos (show (0:ℝ) < 4 by norm_num)]
  have k : cut (middle t) = 0 := by
    rw [cut, Disk.clip, d]
    split <;> linarith
  have z := Patch.linear_crossing i (middle t)
    (by change 1/4 < 1/2 + (2*(t:ℝ)-1)/8; linarith [t.prop.1])
    (by change 1/2 + (2*(t:ℝ)-1)/8 < 3/4; linarith [t.prop.2])
  have l : (track i false (middle t)).val.1 = 2/3*(1 - 2*(middle t:ℝ)) :=
    (Prod.mk.inj (Prod.mk.inj z.1).1).1
  have r : (track i true (middle t)).val.1 = 2/3*(2*(middle t:ℝ) - 1) :=
    (Prod.mk.inj (Prod.mk.inj z.2).1).1
  rw [thread_xy, norm_track, k, d, e]
  change _ = (u * band (Disk.side b u), Disk.side b u/12)
  have f : |Disk.side b u| = |u| := by cases b <;> simp [Disk.side]
  rw [band, f, max_eq_left (by linarith : 1 ≤ 2 - |u|/4)]
  refine Prod.ext (by dsimp only; ring) ?_
  cases b <;> simp only [Disk.side, Bool.false_eq_true, ite_false, ite_true, l, r] <;> linarith

theorem thread_continuous (i b : Bool) : Continuous (thread i b) := by
  have c : Continuous (track i b) :=
    (Patch.arc_continuous i b).fst.subtype_mk _
  exact switch.continuous.comp (slice_continuous.comp (continuous_id.prodMk c))

theorem tile_transverse (i : Bool) :
    Transverse xy (switch '' crossing i) (0,0) := by
  refine ⟨localPlane, fun b => thread i b ∘ middle, Prod.ext (zero_mul _) (zero_div _), ?_, fun b => (thread_continuous i b).comp ?_, ?_⟩
  · intro h
    have e := (slice_eq.mp (switch.injective h)).1
    exact Patch.disjoint_arcs i _ _ (Prod.ext (congrArg Subtype.val e) rfl)
  · unfold middle
    fun_prop
  · exact fun b t => ⟨⟨_, ⟨b, middle t, rfl⟩, rfl⟩, middle_xy i b t⟩

end Jones.Arborescent.Pillow.Geometry.Screen
