import ArborescentTopology.AlexanderDerivative

/-!
# The Alexander coefficient of an unmarked primitive diagram exterior
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Jones.Arborescent.Boundary (det)
open EvenFillings

variable {d e : Diagram}

/-- The normalized symmetric order of the Alexander module. A
determinant-one meridian and a basepoint on the torus are chosen
only for the definition. -/
def normalized (d : Diagram) (a : Primitive d.raw.vec) :=
  delta d a 0 a.companion.choose

theorem normalized_eq (a : Primitive d.raw.vec) (z : Plane) (m : V)
    (u : det m d.raw.vec = 1) : normalized d a = delta d a z m := by
  unfold normalized delta
  rw [invariant (w:=z) a a a.companion.choose_spec u (Homeomorph.refl _)]

theorem unmarked_delta (a : Primitive d.raw.vec) (b : Primitive e.raw.vec)
    (f : (Piece.diagram d).X ≃ₜ (Piece.diagram e).X) :
    normalized d a = normalized e b := by
  unfold normalized delta
  rw [invariant (w:=0) a b a.companion.choose_spec b.companion.choose_spec f]

def a2 (d : Diagram) (a : Primitive d.raw.vec) : ℝ :=
  deriv (deriv (normalized d a)) 1 / 2

theorem unmarked_a2 (a : Primitive d.raw.vec) (b : Primitive e.raw.vec)
    (f : (Piece.diagram d).X ≃ₜ (Piece.diagram e).X) : a2 d a = a2 e b := by
  rw [a2,a2,unmarked_delta a b f]

theorem normalized_values (a : Primitive d.raw.vec) :
    normalized d a 1 = 1 ∧ (∀ t : ℝ, t ≠ 0 → normalized d a t⁻¹ = normalized d a t) ∧
    HasDerivAt (normalized d a) 0 1 ∧ HasDerivAt (deriv (normalized d a)) ((amount d:ℝ)/12) 1 :=
  ⟨(jet d a 0 _ a.companion.choose_spec).symmetric_one,
    (jet d a 0 _ a.companion.choose_spec).symmetric_inv,
    (jet d a 0 _ a.companion.choose_spec).derivatives⟩

theorem index (a : Primitive d.raw.vec) : (amount d:ℝ) = 24 * a2 d a := by
  rw [a2,(normalized_values a).2.2.2.deriv]
  ring

theorem integral (a : Primitive d.raw.vec) : ∃ n : ℕ, a2 d a = n := by
  obtain ⟨m,h,t⟩ := integral_index d.raw a
  change amount d = 24*(m:ℚ) at t
  have e := index a
  rw [t] at e
  push_cast at e
  refine ⟨m.toNat,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  linarith

theorem two_fillings (a : Primitive d.raw.vec) (N : Normalization d) :
    (response N.diagram:ℝ) = 24 * a2 d a := by
  rw [N.difference];exact index a

theorem reference_a2 (p : Primitive reference.raw.vec) : a2 reference p = 1 := by
  have k : amount reference = 24 := (derivative_difference reference_vec).symm.trans
    reference_difference
  have t := index p
  rw [k] at t
  norm_num at t
  linarith

end Jones.Arborescent.Pillow.Geometry.Alexander
