import ArborescentTopology.PlaneCircles

/-!
# The image of an embedded disk surrounds the image of its center
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace Sense

variable {F : Plane → Plane} {x y : Plane} {r : ℝ} {S : Set Plane}

def LiftsAt (F : Plane → Plane) (x : Plane) (r : ℝ) (y : Plane) :=
  Log (fun z => arg (F (around x r z)-y))

theorem essential (c : Continuous F) (e : InjOn F S) (h : 0 < r)
    (q : Within S x r) : ¬ LiftsAt F x r (F x) := by
  let f (z : I × Angle) := F (around x r z.2) - F (around x (-(z.1.val*r)) z.2)
  have t : Continuous f := by unfold f around;have := vector_cont;fun_prop
  have v (i z) : f (i,z) ≠ 0 :=
    sub_ne_zero.mpr fun k => around_ne h i z (e (q.rim z) (opposite_in q i z) k)
  intro w
  have a : Log (fun z => arg (f (0,z))) := by simpa [f,around,LiftsAt] using w
  apply antipodal (f:=fun z => f (1,z)) _ (v 1) (shift_arg t v a)
  intro z
  simp [f,around,vector_half]

theorem missing (c : Continuous F) (q : Within S x r) (v : y ∉ F '' S) :
    LiftsAt F x r y := by
  let f (z : I × Angle) := F (around x (z.1.val*r) z.2) - y
  have t : Continuous f := by unfold f around;have := vector_cont;fun_prop
  have w (i z) : f (i,z) ≠ 0 := sub_ne_zero.mpr fun k => v ⟨_,q i z,k⟩
  obtain ⟨b,h⟩ := phase_quotient.surjective (arg (F x-y))
  have a : Log (fun z => arg (f (0,z))) :=
    ⟨fun _ => b,continuous_const,fun z => by simpa [f,around] using h⟩
  simpa [f,LiftsAt] using shift_arg t w a

theorem clear_center (c : Continuous F) (e : InjOn F S) (h : 0 < r)
    (q : Within S x r) :
    ∀ᶠ y in 𝓝 (F x), ∀ p : I × Angle, F (around x r p.2) ≠ F x + p.1.val • (y-F x) := by
  let f (v : (I × Angle) × Plane) :=
    F (around x r v.1.2) - (F x + v.1.1.val • (v.2-F x))
  have t : Continuous f := by unfold f around;have := vector_cont;fun_prop
  refine Bracket.Model.Ribbon.uniform_test fun z => ?_
  have b : F (around x r z.2) ≠ F x := by
    have j := opposite_in q 0 z.2
    have k := around_ne (x:=x) h 0 z.2
    simp only [show ((0:I):ℝ) = 0 from rfl,zero_mul,neg_zero] at j k
    have g : around x 0 z.2 = x := by simp [around]
    rw [g] at j k
    exact fun p => k (e (q.rim _) j p)
  have v : f (z,F x) ≠ 0 := by simpa [f] using sub_ne_zero.mpr b
  exact (t.continuousAt.eventually_ne v).mono fun _ i => sub_ne_zero.mp i

end Sense

end Jones.Arborescent.Pillow.Geometry.Screen
