import ArborescentTopology.CapGauge

/-!
# Orienting each summand and matching its cap to a common exponent
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

open Comparison
open Direct (halves polarBlock polar_axis polar_skin)
attribute [local instance] radius_connected
attribute [local irreducible] Ball.pt hem polarBlock


variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {a : Cochain Ball (Motion T)} {F : Lift → Motion T} {g : Motion T}
    {A : Set Ball} {d : Cochain RoundThree (Motion T)}

variable {R : Type} [AddCommGroup R] [Module ℚ R] {U : R ≃ₗ[ℚ] R} {B : Set Ball}

structure Based (A : Set Ball) (T : E ≃ₗ[ℚ] E) where
  free : NoFixed T
  c : Cochain RoundThree (Motion T)
  away : Away (Direct.halves A rays) c
  spans : Spanning (Direct.halves A rays) c
  value : Lift → Motion T
  meridian : Motion T
  wound : Wound (pull c (hemi true)) value meridian
  one : meridian.power = 1

theorem based (j : StandardNear A poles) (h : Rich (Direct.halves A rays) T)
    (u : NoFixed T) (q : Direct.AdmissibleCover (Direct.halves A rays))
    (i : IsPreconnected (Direct.halves A rays)) :
    ∃ V : E ≃ₗ[ℚ] E, Nonempty (Based A V) := by
  obtain ⟨_,d,t,s⟩ := h
  have v := t.restrict (hemi_embed true).continuous (U := rays)
    fun x k => mt (right_piece j radial_edge x).mp k
  obtain ⟨F,g,w⟩ := wound v
  rcases w.unit j s t q i with b|b
  · exact ⟨T,⟨⟨u,d,t,s,F,g,w,b⟩⟩⟩
  refine ⟨T⁻¹,⟨⟨u.inv,pushTo (switch T) d,t.push _,s.switch,_,_,
    w.push (switch T),?_⟩⟩⟩
  change -g.power = 1
  rw [b,neg_neg]

def Based.index (P : Based A T) : Cochain Ball ℤ :=
  fun x y => (P.c (hemi true x) (hemi true y)).power

def purePower (U : R ≃ₗ[ℚ] R) (k : Cochain X ℤ) : Cochain X (Motion U) :=
  fun x y => linear U (k x y)

theorem Based.align [FiniteDimensional ℚ R] (P : Based A T) (Q : Based B U) :
    ∃ v, Match rays (adjust v (pull Q.c (hemi true))) (purePower U P.index) := by
  let f (z : Lift) := linear U (P.value z).power
  have b : Primitive (pull (purePower U P.index) wind) f := by
    intro x
    filter_upwards [P.wound.read x] with y t
    change linear U _ * linear U _ = linear U _
    rw [linear_mul,← t,Motion.power_mul]
    rfl
  have v (z) : f (step z 1) = f z * linear U 1 := by
    unfold f
    rw [P.wound.period,zpow_one,Motion.power_mul,P.one,linear_mul]
  obtain ⟨w,t⟩ := Q.free.center Q.meridian Q.one
  exact Q.wound.adjust b v t

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
