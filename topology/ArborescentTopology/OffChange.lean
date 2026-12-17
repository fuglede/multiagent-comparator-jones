import ArborescentTopology.OpenSpanning

/-!
# Changing coordinates and coefficients of a spanning transport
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

variable {D : Type} [Group D] {φ : D →* G} {H : Subgroup G} {A : Set X}
    {c : Cochain X D} {f : X → G}


def adjust (v : X → D) (a : Cochain X D) : Cochain X D :=
  fun x y => v y * a x y * (v x)⁻¹

def pushTo (φ : D →* G) (a : Cochain X D) : Cochain X G :=
  fun x y => φ (a x y)

theorem Away.adjust (a : Away A c) (v : X → D) : Away A (adjust v c) := by
  intro x h
  obtain ⟨g,b⟩ := a x h
  refine ⟨fun z => v z * g z,?_⟩
  filter_upwards [b] with y t
  filter_upwards [t] with z d
  simp only [Coloring.adjust,mul_assoc,inv_mul_cancel_left,d]

theorem Away.push (a : Away A c) (φ : D →* G) : Away A (pushTo φ c) := by
  intro x h
  obtain ⟨g,b⟩ := a x h
  refine ⟨φ ∘ g,?_⟩
  filter_upwards [b] with y t
  filter_upwards [t] with z d
  simp only [pushTo,Function.comp_apply,← map_mul,d]

theorem Match.push {d} (a : Match A c d) (φ : D →* G) :
    Match A (pushTo φ c) (pushTo φ d) :=
  fun x h => (a x h).mono fun _ e => congrArg φ e

theorem Reduce.adjust {v : X → D} (a : Reduce A (adjust v c) φ H f) :
    Reduce A c φ H (fun x => (φ (v x))⁻¹ * f x) := by
  intro x h
  filter_upwards [a x h] with y t
  simpa only [Coloring.adjust,map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc] using t
variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

theorem Spanning.adjust {c : Cochain X (Motion T)} (a : Spanning A c) (v : X → Motion T) :
    Spanning A (adjust v c) := by
  intro G _ φ H f k x h
  apply (change_base (φ := φ) (a := v x) (v := (φ (v x))⁻¹ * f x)
    (w := f x) (H := H) (by simp)).mp
  exact a φ H _ k.adjust x h

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
