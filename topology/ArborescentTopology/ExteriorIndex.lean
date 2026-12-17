import ArborescentTopology.IntrinsicOrder

/-!
# The normalized Alexander coefficient of an unmarked exterior space
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D] {n l : ℝ} {d : Diagram}

/-- The coefficient is specified purely in terms of the space and rational
orders of its fundamental groups. No covering, framing or diagram is input. -/
def HasCoefficient (B : Type) [TopologicalSpace B] (n : ℝ) :=
  ∃ p : Polynomial ℚ, OrderOf B p ∧ p.eval 1 = 1 ∧ p.reverse = p ∧ Even p.natDegree ∧
    deriv (deriv (symmetric p)) 1 / 2 = n

theorem HasCoefficient.unique (u : HasCoefficient B n) (v : HasCoefficient B l) : n = l := by
  obtain ⟨p,h,_,_,_,rfl⟩ := u
  obtain ⟨q,k,_,_,_,rfl⟩ := v
  rw [h.unique k]

theorem HasCoefficient.transport [CompactSpace B] [T2Space B] [T2Space D]
    (h : HasCoefficient B n) (e : B ≃ₜ D) : HasCoefficient D n := by
  obtain ⟨p,u,v⟩ := h
  exact ⟨p,u.transport e,v⟩

theorem diagram_coefficient (a : Primitive d.raw.vec) :
    HasCoefficient (Piece.diagram d).X (a2 d a) := by
  have t := jet d a 0 _ a.companion.choose_spec
  exact ⟨_,diagram_order a,t.at_one,t.reciprocal,t.even,rfl⟩

variable [T2Space B] [CompactSpace B] {A : Set Ball} {C : TangleCover B A}

theorem exterior_coefficient (j : Charts.Axial C) (r : Ball.Relative A d.realize)
    (a : Primitive d.raw.vec) : HasCoefficient B (a2 d a) := by
  have t := jet d a 0 _ a.companion.choose_spec
  exact ⟨_,tangle_order j r a,t.at_one,t.reciprocal,t.even,rfl⟩

theorem exterior_index (j : Charts.Axial C) (r : Ball.Relative A d.realize)
    (a : Primitive d.raw.vec) (h : HasCoefficient B n) :
    (amount d : ℝ) = 24 * n ∧ ∃ k : ℕ, n = k := by
  rw [h.unique (exterior_coefficient j r a)]
  exact ⟨index a,integral a⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
