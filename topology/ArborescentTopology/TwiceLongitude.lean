import ArborescentTopology.EvenCaps

/-!
# The second filling changes the actual meridian by twice the preferred longitude
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Branched Charts Periods Patch
open Jones.Arborescent.Boundary (det vec)
attribute [local instance] Branched.two_pos

def mu : V := ⟨0,-1⟩
def eta : V := ⟨1,0⟩
def direction (i : Bool) := vec mu eta 1 (number i)

theorem direction_det (i : Bool) : det (direction i) eta = 1 := by cases i <;> rfl

theorem surgery_action (i : Bool) (a b : ℤ) :
    (across (marking i)).linearPart.act ⟨-a,b⟩ = vec mu eta a (b + (number i:ℤ)*a) := by
  apply V.eq <;> simp [across,Pillow.compose,reflection,marking,M.mul,M.act,vec,mu,eta,
    _root_.add_comm]

theorem surgery_periods (i : Bool) (z : Plane) (a b : ℤ) :
    HEq (induced (lift_continuous (across (marking i))) (wrap z) (Periods.cycle z ⟨-a,b⟩))
      (Periods.cycle (affine (across (marking i)) z) (vec mu eta a (b + (number i:ℤ)*a))) := by
  rw [← surgery_action]
  exact chart_image _ _ _

/-- Equality of the actual maps of tori, including the offset. -/
theorem surgery_map (u : Torus) :
    lift (across (marking true)) u =
      lift (across (marking false)) (lift ⟨M.twist (-2),⟨0,0⟩⟩ u) := by
  rw [lift_comp]
  rfl

theorem meridian_line (i : Bool) (t : ℝ) :
    lift (across (marking i)) (phase (-t),0) = line (direction i) ⟨1,0⟩ t := by
  change lift _ (wrap (-t,0)) = _
  rw [lift_wrap,line]
  apply congrArg wrap
  simp [across,Pillow.compose,M.mul,M.plus,M.act,reflection,marking,affine,Pillow.shift,
    Pillow.linear,direction,vec,mu,eta]
  ring

namespace Exterior

variable {X : Type} [TopologicalSpace X] {d : Diagram} (U : Exterior X d)
variable [CompactSpace X] [T2Space X]

theorem preferred (h : d.raw.vec = eta) (l : LocalExtension X) :
    Framing U.cover mu eta := by
  have t := U.profile
  rw [h] at t
  exact t.frame l rfl

def disk (i : Bool) (z : Diamond) : (U.filled i).Space := (U.filled i).right (z,0)

theorem disk_meridian (i : Bool) :
    IsEmbedding (U.disk i) ∧
    (∀ z, U.disk i z ∈ Set.range (U.filled i).left ↔ SumBall.norm z.val = 1) ∧
    ∀ t : ℝ, U.disk i (rim (phase (-t))) =
      (U.filled i).left (U.cover.port (line (direction i) ⟨1,0⟩ t)) := by
  refine ⟨(U.filled i).right_embedding.comp ?_,?_,?_⟩
  · have c : Continuous (fun z : Diamond => (z,(0:Angle))) := continuous_id.prodMk continuous_const
    exact (c.isClosedEmbedding (fun _ _ e => congrArg Prod.fst e)).isEmbedding
  · intro z
    rw [disk,filled,meets_left,cap_wall,wall_iff]
  intro t
  rw [← meridian_line]
  exact ((U.gluing i _ _).mpr ⟨(phase (-t),0),rfl,rfl⟩).symm

theorem core_knot (i : Bool) :
    IsEmbedding ((U.filled i).right ∘ core) ∧
    IsOpen ((U.filled i).right '' (Set.range wall)ᶜ) ∧
    Set.range ((U.filled i).right ∘ core) ⊆ (U.filled i).right '' (Set.range wall)ᶜ := by
  refine ⟨(U.filled i).right_embedding.comp core_embedding,?_,?_⟩
  · rw [← U.outside]
    exact (isCompact_range (U.filled i).left_continuous).isClosed.isOpen_compl
  rintro _ ⟨t,rfl⟩
  exact ⟨_,core_inside t,rfl⟩

end Exterior

end Jones.Arborescent.Pillow.Geometry.EvenFillings
