import ArborescentTopology.PlaneAntipodal

/-!
# A small circle maps essentially about the center under a local injection
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace Sense

variable {F : Plane → Plane} {x y : Plane} {r : ℝ} {S : Set Plane}

def around (x : Plane) (r : ℝ) (z : Angle) := x + r • vector z

def Within (S : Set Plane) (x : Plane) (r : ℝ) :=
  ∀ t : I, ∀ z, around x (t.val*r) z ∈ S

theorem Within.rim (q : Within S x r) (z : Angle) : around x r z ∈ S := by
  simpa using q 1 z

theorem small_circle (h : S ∈ 𝓝 x) : ∃ r : ℝ, 0 < r ∧ Within S x r := by
  let f (z : (I × Angle) × ℝ) := around x (z.1.1.val*z.2) z.1.2
  have t : Continuous f := by unfold f around;have := vector_cont;fun_prop
  have m : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p : I × Angle, f (p,r) ∈ S := by
    refine Bracket.Model.Ribbon.uniform_test fun z => ?_
    exact (t.tendsto (z,0)).eventually (by simpa [f,around] using h)
  obtain ⟨r,k,l⟩ := ((m.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).and
    self_mem_nhdsWithin).exists
  exact ⟨r,l,fun i z => k (i,z)⟩

theorem opposite_in (q : Within S x r) (i : I) (z) :
    around x (-(i.val*r)) z ∈ S := by
  simpa [around,vector_half] using q i (z+phase 1)

theorem around_ne (h : 0 < r) (i : I) (z) :
    around x r z ≠ around x (-(i.val*r)) z := by
  apply ne_of_apply_ne (fun v => v-x)
  simp only [around,add_sub_cancel_left]
  apply sub_ne_zero.mp
  rw [← sub_smul]
  exact smul_ne_zero (show r - -(i.val*r) ≠ 0 from
    (by linarith [mul_nonneg i.prop.1 h.le])) (vector_ne z)

theorem shift_arg {f : I × Angle → Plane} (c : Continuous f) (p : ∀ i z, f (i,z) ≠ 0)
    (a : Log (fun z => arg (f (0,z)))) : Log (fun z => arg (f (1,z))) :=
  shift (arg_of c (fun z => p z.1 z.2)) a

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
