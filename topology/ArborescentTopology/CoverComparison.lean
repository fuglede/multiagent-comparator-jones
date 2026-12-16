import ArborescentTopology.BranchPeriod

/-!
# Uniqueness of the standard branched double cover of a link in the three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y]
variable {τ : X → X} {ρ : Y → Y} {r : X → RoundThree} {s : Y → RoundThree}
variable {K L : Set RoundThree}

/-- Equivariant equivalence over the identity, with no choice of diagram
or of a meridian system and no connectedness assumption on the link. -/
theorem unique (h : BranchMap r τ K) (j : BranchMap s ρ K)
    (a : Standard τ) (b : Standard ρ) :
    ∃ e : X ≃ₜ Y, s ∘ e = r ∧ ∀ x, e (τ x) = ρ (e x) := by
  obtain ⟨_,u⟩ := round_potential (access h a) (complement_open h)
    ((colors h).difference (colors j) a b)
  exact (colors h).equivalent (colors j) u

/-- A homeomorphism of pairs lifts to a homeomorphism of the total spaces. -/
theorem lift_pair (h : BranchMap r τ K) (j : BranchMap s ρ L)
    (a : Standard τ) (b : Standard ρ) (f : RoundThree ≃ₜ RoundThree) (t : f '' K = L) :
    ∃ e : X ≃ₜ Y, s ∘ e = f ∘ r ∧ ∀ x, e (τ x) = ρ (e x) := by
  have v := h.transport f
  rw [t] at v
  exact unique v j a b

theorem presented (P : Diagram.Presentation L) (h : BranchMap r τ K) (a : Standard τ)
    (i : Ambient K L) : Nonempty (X ≃ₜ (Branched.closure P).Space) := by
  obtain ⟨_,_,_,j,_,b⟩ := standard_cover P
  obtain ⟨H,_,t⟩ := i
  obtain ⟨e,_⟩ := lift_pair h j a b (H.atTime 1) t
  exact ⟨e⟩

theorem isotopic (P : Diagram.Presentation K) (Q : Diagram.Presentation L) (t : Ambient K L) :
    Nonempty ((Branched.closure P).Space ≃ₜ (Branched.closure Q).Space) := by
  obtain ⟨_,_,_,j,_,b⟩ := standard_cover P
  exact presented Q j b t

end Jones.Arborescent.Pillow.Geometry.Comparison
