import ArborescentTopology.Protected

/-!
# Integral translations interchange the attaching halves with the correct order
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

open Patch (Diamond)
open Diagram (toggle)

attribute [local irreducible] Ball.pt wedge slice embed SumBall.chart

def flipZ (u v : Bool) (z : ℝ) := reflectAxis u (reflectAxis v z)

theorem axis_abs (i : Bool) (x : ℝ) : |reflectAxis i x| = |x| := by
  cases i <;> simp [reflectAxis]

def flipW (u v : Bool) (p : Wedge) : Wedge :=
  ⟨(reflectAxis u p.val.1, reflectAxis v p.val.2.1, flipZ u v p.val.2.2), by
    simpa only [flipZ, norm, axis_abs] using p.prop⟩

def flipD (u v : Bool) (d : Diamond) : Diamond :=
  ⟨(reflectAxis v d.val.1, flipZ u v d.val.2), by
    simpa only [flipZ, axis_abs] using d.prop⟩

theorem flip_wedge (u v : Bool) (p : Wedge) :
    lift M.one (shiftBy u v) (wedge p) = wedge (flipW u v p) := by
  apply determine
  · rw [(flip_view ..).1, xy_wedge, xy_wedge]
    refine Prod.ext rfl ?_
    change reflectAxis v (-p.val.2.1 / 2) = -reflectAxis v p.val.2.1 / 2
    cases v <;> simp [reflectAxis]
    ring
  · rw [(flip_view ..).2, alt_wedge, alt_wedge]
    rfl

theorem flip_stretch (u v : Bool) (p : Wedge) :
    straighten (flipW u v p) = flipW u v (straighten p) := by
  apply Subtype.ext
  rw [straighten_apply, straighten_apply]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  let x := p.val.1
  let y := p.val.2.1
  let z := p.val.2.2
  have e (w : ℝ) : stretch (reflectAxis u x) (flipZ u v z) w = stretch x z w := by
    simp only [stretch, liftRay, width, flipZ, axis_abs]
  change stretch (reflectAxis u x) (flipZ u v z) (reflectAxis v y) =
    reflectAxis v (stretch x z y)
  rw [e]
  cases v
  · rfl
  · exact stretch_neg ..

def flipI (u : Bool) (t : I) := if u then σ t else t

theorem flip_coord (u v : Bool) (s : I) (d : Diamond) :
    flipW u v (SumBall.coord s d) = SumBall.coord (flipI u s) (flipD u v d) := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  simp only [flipW, flipD, SumBall.coord, norm, flipZ, axis_abs]
  cases u <;> simp [flipI, reflectAxis, coe_symm_eq]
  ring

theorem flip_slice (u v : Bool) (s : I) (d : Diamond) :
    lift M.one (shiftBy u v) (slice s d) = slice (flipI u s) (flipD u v d) := by
  rw [slice, slice, SumBall.chart, Homeomorph.trans_apply, Homeomorph.trans_apply, flip_wedge]
  apply congrArg wedge
  apply straighten.injective
  rw [flip_stretch, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, flip_coord]

theorem flip_embed (u v i : Bool) (x : Ball) :
    lift M.one (shiftBy u v) (embed i x) =
    embed (toggle u i) (lift M.one (shiftBy u v) x) := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [embed_slice, flip_slice, flip_slice, embed_slice]
  have e : flipI u (SumBall.scale i s) = SumBall.scale (toggle u i) (flipI u s) := by
    apply Subtype.ext
    cases u <;> cases i <;> simp [flipI, SumBall.scale, bit, toggle, coe_symm_eq] <;> ring
  rw [e]

def attach (right : Bool) (A J : Set Ball) := if right then join A J else join J A

theorem flip_attach (u v i : Bool) (A J : Set Ball) :
    action M.one (shiftBy u v) (attach i A J) = attach (toggle u i)
      (action M.one (shiftBy u v) A) (action M.one (shiftBy u v) J) := by
  change lift _ _ '' _ = attach _ (lift _ _ '' A) (lift _ _ '' J)
  cases i <;> cases u <;> simp only [attach, toggle, Bool.not_false, Bool.not_true, ite_true,
    ite_false, Bool.false_eq_true, join, Set.image_union, Set.image_image,
    flip_embed, Set.union_comm]

end Jones.Arborescent.Pillow.Geometry.Insertion
