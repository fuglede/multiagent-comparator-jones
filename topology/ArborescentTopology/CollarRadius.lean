import ArborescentTopology.CollarNear

/-!
# A uniform radius of injectivity for a lifted planar strip
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling
namespace Cabling

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {r s : ℝ}

open Bracket.Model.Ribbon

namespace Collar

variable {x y : ℝ} {F : Angle × ℝ → Plane} {g : Angle → ℝ}

def Fits (F : Angle × ℝ → Plane) (g : Angle → ℝ) (r : ℝ) :=
  (∀ h : ℝ, |h| < 2*r → ∀ z, Local F (z,h)) ∧
  InjOn (stack F g) {v | dist v.2 0 < 2*r}

theorem stack_near (p : Immersed F) (q : Continuous g) (k : Function.Injective (line F g))
    (z y : Angle) :
    ∀ᶠ v : Normal × Normal in 𝓝 ((z,0),(y,0)),
      stack F g v.1 = stack F g v.2 → v.1 = v.2 := by
  by_cases e : z = y
  · subst y
    exact stack_same p g z
  have t := stack_cont p.cont q
  have l : stack F g (z,0) ≠ stack F g (y,0) := by
    simpa [stack,line] using k.ne e
  have b := (isOpen_ne_fun (t.comp continuous_fst) (t.comp continuous_snd)).mem_nhds
    (x:=((z,(0:Plane)),(y,(0:Plane)))) l
  exact Eventually.mono b fun _ v h => (v h).elim

theorem radius (p : Immersed F) (q : Continuous g) (k : Function.Injective (line F g)) :
    ∃ r : ℝ, 0 < r ∧ Fits F g r := by
  let f (z : Angle × Angle) (v : Plane × Plane) : Normal × Normal :=
    ((z.1,v.1),(z.2,v.2))
  have c : Continuous (Function.uncurry f) := by unfold Function.uncurry f;fun_prop
  have t : ∀ᶠ v : Plane × Plane in 𝓝 0, ∀ z : Angle × Angle,
      stack F g (z.1,v.1) = stack F g (z.2,v.2) → (z.1,v.1) = (z.2,v.2) :=
    uniform_test fun z => (c.tendsto (z,0)).eventually (stack_near p q k z.1 z.2)
  obtain ⟨r,h,u⟩ := Metric.eventually_nhds_iff.mp t
  obtain ⟨s,j,l⟩ := Metric.eventually_nhds_iff.mp p.open_near
  let b := min r s / 2
  have e : 2*b = min r s := by unfold b;ring
  refine ⟨b,by unfold b;positivity,?_,?_⟩
  · intro y v
    rw [e] at v
    apply l
    rw [Real.dist_eq,sub_zero]
    exact (lt_min_iff.mp v).2
  intro x a y d w
  refine u (y:=(x.2,y.2)) ?_ (x.1,y.1) w
  rw [Prod.dist_eq]
  exact (max_lt a d).trans_le (e.trans_le (min_le_left _ _))

end Collar

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
