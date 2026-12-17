import ArborescentTopology.OffConnected

/-!
# Testing transport through arbitrary target groups and changes of frame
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


def Reduce (A : Set X) (c : Cochain X D) (φ : D →* G) (H : Subgroup G) (f : X → G) :=
  ∀ x ∉ A, ∀ᶠ y in 𝓝 x, (f y)⁻¹ * (φ (c x y) * f x) ∈ H

def base (φ : D →* G) (H : Subgroup G) (v : G) :=
  H.comap ((MulAut.conj v⁻¹).toMonoidHom.comp φ)

theorem base_mem {v : G} {x : D} : x ∈ base φ H v ↔ v⁻¹ * (φ x * v) ∈ H := by
  change v⁻¹ * φ x * v⁻¹⁻¹ ∈ H ↔ _
  rw [inv_inv,mul_assoc]

theorem Reduce.restrict (h : Reduce A c φ H f) {i : Y → X} (t : Continuous i)
    {B : Set Y} (k : ∀ y, y ∉ B → i y ∉ A) : Reduce B (pull c i) φ H (f ∘ i) :=
  fun y u => t.continuousAt.eventually (h _ (k y u))

theorem Reduce.of_match (h : Reduce A c φ H f) {d} (k : Match A c d) :
    Reduce A d φ H f := by
  intro x t
  filter_upwards [h x t,k x t] with y u v
  rwa [← v]

theorem move_base {v w : G} {a : D} (h : w⁻¹ * (φ a * v) ∈ H)
    (x : D) (u : x ∈ base φ H v) : a*x*a⁻¹ ∈ base φ H w := by
  rw [base_mem] at u ⊢
  have t := H.mul_mem (H.mul_mem h u) (H.inv_mem h)
  simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] using t

theorem Reduce.along (h : Reduce A c φ H f) (k : IsPreconnected Aᶜ)
    {g : X → D} (b : Trivial A c g) {x y : X} (u : x ∉ A) (v : y ∉ A) :
    (f y)⁻¹ * (φ (g y * (g x)⁻¹) * f x) ∈ H := by
  let P (x y : X) := (f y)⁻¹ * (φ (g y * (g x)⁻¹) * f x) ∈ H
  refine k.induction₂ P ?_ ?_ ?_ (x := x) (y := y) u v
  · intro p z
    filter_upwards [(h p z).filter_mono nhdsWithin_le_nhds,
      (b p z).filter_mono nhdsWithin_le_nhds] with q d r
    unfold P
    rwa [← r,mul_inv_cancel_right]
  · intro p q r _ _ _ a b
    unfold P at *
    simpa only [map_mul,map_inv,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]
      using H.mul_mem b a
  intro p q _ _ a
  unfold P at *
  simpa only [map_mul,map_inv,mul_inv_rev,inv_inv,mul_assoc] using H.inv_mem a

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
