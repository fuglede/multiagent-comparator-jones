import ArborescentTopology.NorthPole

/-!
# Plane coordinates away from an arbitrary point of the pillow sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

def denom (u : Plane) := u.1^2 + u.2^2 + 1

theorem denom_pos (u : Plane) : 0 < denom u := by unfold denom;positivity

def embedPt (u : Plane) : Round :=
  ⟨((2*u.1/denom u, 2*u.2/denom u),1-2/denom u),by
    simp only [squares]
    have := (denom_pos u).ne'
    field_simp
    unfold denom
    ring⟩

theorem embed_ne (u : Plane) : embedPt u ≠ north := by
  rw [ne_eq,← pole_iff]
  simp [embedPt,(denom_pos u).ne']

def projectPt (x : Round) : Plane :=
  (x.val.1.1 / (1 - x.val.2),x.val.1.2 / (1 - x.val.2))

theorem project_embed (u) : projectPt (embedPt u) = u := by
  have := (denom_pos u).ne'
  apply Prod.ext <;> simp [projectPt,embedPt] <;> field_simp

theorem embed_project (x) (h : x ≠ north) : embedPt (projectPt x) = x := by
  have b := mt (pole_iff x).mp h
  have d : denom (projectPt x) = 2/(1 - x.val.2) := by
    have := x.prop
    unfold squares at this
    simp only [denom,projectPt]
    field_simp
    linarith
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext <;> simp only [embedPt,d] <;> simp only [projectPt] <;> field_simp
  simp only [embedPt,d]
  field_simp
  ring

def chart : Plane ≃ₜ {x : Round // x ≠ north} where
  toFun x := ⟨_,embed_ne x⟩
  invFun x := projectPt x.val
  left_inv := project_embed
  right_inv x := Subtype.ext (embed_project _ x.prop)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have c : Continuous denom := by unfold denom;fun_prop
    fun_prop (disch := exact fun x => (denom_pos x).ne')
  continuous_invFun := by
    unfold projectPt
    fun_prop (disch := exact fun x => mt (pole_iff _).mp x.prop)

abbrev Away (p : Boundary) := {x : Boundary // x ≠ p}

theorem plane_chart (p : Boundary) : Nonempty (Plane ≃ₜ Away p) := by
  obtain ⟨e,h⟩ := to_north (sphere p)
  let a := sphere.trans e
  have u (x) : a x ≠ north ↔ x ≠ p := by
    rw [← show a p = north from h,ne_eq,a.injective.eq_iff]
  exact ⟨chart.trans (a.subtype (fun x => (u x).symm)).symm⟩

def plane (p : Boundary) := (plane_chart p).some

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
