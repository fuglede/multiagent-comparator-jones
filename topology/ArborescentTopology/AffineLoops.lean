import ArborescentTopology.AffineLower

/-!
# Reductions of a flat connection contain the based holonomy up to conjugation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

open Module Patch

variable {E : Type} [AddCommGroup E] [Module ℚ E] {T : E ≃ₗ[ℚ] E}

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]

theorem full_conjugate {S U : Set (Motion T)} (h : Motion.Full S) (y : Motion T)
    (t : ∀ x ∈ S, y * x * y⁻¹ ∈ U) : Motion.Full U := by
  constructor
  · obtain ⟨x,a,b⟩ := h.1
    refine ⟨_,t x a,?_⟩
    rw [Motion.power_mul,Motion.power_mul,Motion.power_inv]
    omega
  intro L l
  let e := T ^ y.power
  have v := h.2 (L.comap e.toLinearMap) (by
    intro x u k
    obtain ⟨p,q⟩ := x.conjugate y k
    exact Submodule.mem_comap.mpr (q ▸ l _ (t x u) p))
  apply Submodule.eq_top_iff'.mpr
  intro z
  obtain ⟨w,rfl⟩ := e.surjective z
  exact Submodule.mem_comap.mp ((Submodule.eq_top_iff'.mp v) w)

theorem contains_loops (H : Subgroup G) (w : System X G) (s : Periods.Small X) (f : X → G)
    (u : ∀ x, ∀ᶠ y in 𝓝 x, (f y)⁻¹ * (w.increment s x y * f x) ∈ H)
    (x : X) (p : Route x x) : (f x)⁻¹ * (w.val p * f x) ∈ H := by
  have t : Tracks w (fun z g => (f z)⁻¹ * g ∈ H) := by
    apply tracks_local s
    intro a
    filter_upwards [u a] with b k
    intro g
    rw [← H.mul_mem_cancel_left k]
    simp only [mul_assoc,mul_inv_cancel_left]
  exact (t p (f x)).mp (by simp)

theorem extend_flat {j : X → Y} (e : IsOpenEmbedding j) {c : Cochain X G} (h : Flat c) :
    ∃ d : Cochain Y G, pull d j = c ∧
      ∀ x : X, ∃ f, ∀ᶠ y in 𝓝 (j x), PrimitiveAt d f y := by
  let a := fun x => Function.extend j (c x) (fun _ => 1)
  let d := Function.extend j a (fun _ _ => 1)
  have r (x y) : d (j x) (j y) = c x y := by
    simp only [d,a,e.injective.extend_apply]
  refine ⟨d,funext fun x => funext (r x),fun x => ?_⟩
  obtain ⟨g,b⟩ := h x
  let f := Function.extend j g (fun _ => 1)
  have u (y) : f (j y) = g y := e.injective.extend_apply _ _ _
  refine ⟨f,?_⟩
  rw [← e.map_nhds_eq,eventually_map]
  filter_upwards [b] with y v
  unfold PrimitiveAt
  rw [← e.map_nhds_eq,eventually_map]
  filter_upwards [v] with z l
  rw [r,u,u,l]

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
