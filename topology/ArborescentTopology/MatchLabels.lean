import ArborescentTopology.CrossingRelation

/-!
# Extending a common coset through a crossing interval
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {G : Type} [Group G] {c : Cochain RoundThree G}
variable {P : Projection K n}

open Winding LocalCrossing Patch
variable {x y : K} {F : Frame P x y} {r t d : ℝ} {a b : Bool}

variable {z : Space}

variable (W : Window F t d c) (A : Labels K c)

variable {H : Subgroup G} {w : RoundThree}

def Labels.Agree (H : Subgroup G) :=
  ∀ x, x ∈ visible K true → x ∈ visible K false → A.value x ∈ H

def Labels.Fits (H : Subgroup G) (x : RoundThree) (g : RoundThree → G) :=
  ∀ᶠ u in 𝓝 x, PrimitiveAt c g u ∧ ∀ i, u ∈ visible K i → (g u)⁻¹ * A.read i u ∈ H

theorem Labels.fits_visible [CompactSpace K] (P : Projection K n) (k : A.Agree H)
    {i} (m : w ∈ visible K i) : A.Fits H w (A.read i) := by
  filter_upwards [(visible_open i P).mem_nhds m] with u h
  refine ⟨A.prim _ _ h,fun j v => ?_⟩
  cases i <;> cases j
  · simp
  · simpa only [Labels.value,mul_inv_rev,inv_inv] using H.inv_mem (k _ v h)
  · exact k _ h v
  simp

theorem Window.mixed (k : A.Agree H) (a b) :
    (W.ratio A true b)⁻¹ * W.ratio A false a ∈ H := by
  obtain ⟨z,p,q,_⟩ := quadrants W.pos t a b
  have v := stripe_sub true b p
  have y := k _ ((W.exposed v true).mpr ⟨_,p⟩) ((W.exposed v false).mpr ⟨_,q⟩)
  rw [← W.compare_stripe A true b p,← W.compare_stripe A false a q,
    mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]
  exact y

theorem Window.transition (k : A.Agree H) (i a) :
    (W.ratio A true false)⁻¹ * W.ratio A i a ∈ H := by
  cases i
  · exact W.mixed A k _ _
  have t := H.mul_mem (W.mixed A k true false) (H.inv_mem (W.mixed A k true a))
  simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using t

theorem Window.fits (k : A.Agree H) :
    A.Fits H (atHeight (P.project x) t) (fun u => W.read u * W.ratio A true false) := by
  have h : map (boxMap F) (𝓝 ((0,t) : Space)) = 𝓝 (boxMap F (0,t)) :=
    box_nhds F.near.self_of_nhds.2
  rw [Labels.Fits,← box_center F t,← h,eventually_map]
  filter_upwards [box_near W.pos t] with z u
  refine ⟨(W.prim _ u).right _,fun i a => ?_⟩
  obtain ⟨b,l⟩ := (W.exposed u i).mp a
  rw [mul_inv_rev,mul_assoc,W.compare_stripe A _ _ l]
  exact W.transition A k _ _

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
