import ArborescentTopology.PlaneBridge

/-!
# A period inside a thin strip of a perturbed height function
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

open Winding

variable {U V W : Set Plane} {x y : Plane} {g h : Plane → ℝ}

def horizontalLine (y : ℝ) (s : ℝ) : Plane := (2*s,y)

theorem horizontal_period {d : ℝ} (p : ∀ t, ((t,d) : Plane) ∈ U) :
    JoinedIn U ((0,d) : Plane) (across (0,d)) := by
  have c : Continuous (horizontalLine d) := (continuous_const.mul continuous_id).prodMk continuous_const
  exact JoinedIn.ofLine c.continuousOn (by simp [horizontalLine]) (by simp [horizontalLine,across])
    (by rintro _ ⟨z,_,rfl⟩;exact p _)

theorem strip_period {r d : ℝ} (b : 0 < r) (c : Continuous g)
    (w : ∀ x, g (across x) = g x) (t : ∀ x, |g x - x.2| ≤ d) :
    ∃ z, JoinedIn {x | |g x| < r} z (across z) := by
  let A := {x | g x < r}
  let B := {x | -r < g x}
  have e : A ∪ B = univ := eq_univ_of_forall (fun x => by
    change g x < r ∨ -r < g x
    by_cases h : g x < r <;> first | exact .inl h | right;linarith)
  have f : Stable A := fun x => by simp [A,w]
  have l : Stable B := fun x => by simp [B,w]
  have a : ∀ i, (i,-d) ∈ A := fun i => by
    have q : g (i,-d) - -d ≤ d := (abs_le.mp (t (i,-d))).2
    exact show g (i,-d) < r by linarith
  have m : ∀ i, (i,d) ∈ B := fun i => by
    have q : -d ≤ g (i,d) - d := (abs_le.mp (t (i,d))).1
    exact show -r < g (i,d) by linarith
  obtain ⟨z,h⟩ := connected_bridge (isOpen_lt c continuous_const)
    (isOpen_lt continuous_const c) e f l (horizontal_period a) (horizontal_period m)
  exact ⟨z,h.mono (fun x k => show |g x| < r from abs_lt.mpr ⟨k.2,k.1⟩)⟩

theorem periodic_strip {r : ℝ} (b : 0 < r) {u : Torus → ℝ} (p : Continuous u) :
    ∃ z, JoinedIn {x : Plane | |x.2 + u (wrap x)| < r} z (across z) := by
  obtain ⟨d,l⟩ := isCompact_univ.bddAbove_image p.abs.continuousOn
  refine strip_period (g:=fun x => x.2 + u (wrap x)) (d:=d) b
    (continuous_snd.add (p.comp wrap_quotient.continuous)) (fun x => ?_) (fun x => ?_)
  · have t : wrap (across x) = wrap x := Prod.ext (AddCircle.coe_add_period ..) rfl
    rw [t]
    rfl
  rw [add_sub_cancel_left]
  exact l ⟨_,mem_univ _,rfl⟩

end Cabling
end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
