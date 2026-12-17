import ArborescentTopology.PretzelPages

/-!
# Homogeneous coordinates on a vertical twist box
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Screen (xy alt switch switch_slice xy_wedge alt_wedge)
open Ball (Relative)

def tilt (x : Ball) := switch.symm (Screen.lift M.turn ⟨0,1⟩ (switch x))

theorem tilt_relative {A B : Set Ball} (h : Relative A B) :
    Relative (action M.turn ⟨0,1⟩ A) (tilt '' B) := by
  have v := action_relative (h.trans (Relative.of_fixed switch Screen.switch_fixed rfl))
    M.turn ⟨0,1⟩ (by decide)
  refine v.trans (Relative.of_fixed switch.symm ?_ ?_)
  · intro p
    exact switch.symm_apply_eq.mpr (Screen.switch_fixed _).symm
  rw [action,Ball.applyMap,Set.image_image,Set.image_image]
  rfl

def bar (t : I) (p : Plane) := tilt (slice t (diskPoint p))

theorem tilt_view (t : I) (p : Plane) :
    xy (switch (bar t p)) = (-p.1 / weight p,(1-2*(t:ℝ)) / weight p) ∧
    alt (switch (bar t p)) = p.2 / weight p := by
  rw [bar,tilt,Homeomorph.apply_symm_apply,(Screen.turn_view _).1,(Screen.turn_view _).2,
    switch_slice,xy_wedge,alt_wedge]
  change (-(inside p).1/2,-((2*(t:ℝ)-1)*(1-SumBall.norm (inside p)))) = _ ∧ (inside p).2 = _
  rw [gap,inside]
  exact ⟨Prod.ext (by dsimp only;ring) (by dsimp only;ring),rfl⟩

structure Vertex where
  a : ℝ
  c : ℝ
  b : ℝ
  z : ℝ

namespace Vertex

def total (v : Vertex) := |v.a|+|v.c|+|v.b|+|v.z|
def see (v : Vertex) := ray4 v.a v.c v.b v.z

def old (v : Vertex) (x : ℝ) := |v.a|+|v.c|+|v.b|-|x|
def pin (v : Vertex) (x : ℝ) := (-x / v.old x,v.z / v.old x)
def time (v : Vertex) (x : ℝ) := (1 - v.c / v.old x)/2

variable {v : Vertex} {x : ℝ} {t : I}

theorem weight_pin (j : 0 < v.old x) : weight (v.pin x) = v.total / v.old x := by
  simp only [weight,pin,abs_div,abs_of_pos j,abs_neg]
  field_simp
  unfold total old
  ring

theorem total_pos (j : 0 < v.old x) : 0 < v.total := by
  unfold old at j
  unfold total
  linarith [abs_nonneg x,abs_nonneg v.z]

theorem old_view (j : 0 < v.old x) (h : (t:ℝ) = v.time x) :
    let y := switch (bar t (v.pin x))
    xy y = (x / v.total,v.c / v.total) ∧ alt y = v.z / v.total ∧
      room y = (|v.a|+|v.b|)/v.total := by
  have k := total_pos j
  have r : xy (switch (bar t (v.pin x))) = (x / v.total,v.c / v.total) ∧
      alt (switch (bar t (v.pin x))) = v.z / v.total := by
    rw [(tilt_view ..).1,(tilt_view ..).2,weight_pin j,h,time,pin]
    simp only [Prod.mk.injEq]
    refine ⟨⟨?_,?_⟩,?_⟩ <;> field_simp
    ring
  refine ⟨r.1,r.2,?_⟩
  rw [room,r.1,r.2]
  simp only [abs_div,abs_of_pos k]
  field_simp
  unfold total
  ring

end Vertex

end Jones.Arborescent.Pillow.Geometry.Weave
