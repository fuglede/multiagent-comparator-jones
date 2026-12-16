import ArborescentTopology.Attachments
import Proofs.ConwayMain

/-!
# From normalized coefficients to simultaneous marked collar replacement

The cost here is the number of shear letters. The conclusion records
the actual homeomorphism of the collared spaces for all choices of
outer pieces. Neither a three-dimensional realization of the connector
diagram nor minimal crossing number is part of the hypothesis.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Jones.Arborescent.Tree Assembly Raw Raw.Laurent

theorem from_jones {x y : Expr} {v : Poly} {w : ℤ} (r : Represents x y w v)
    (u : V.UnitVal (value v)) (ρ : Marks) :
    ∃ b, ∃ p : Picture b, Trace ρ x y p ∧ b.score.curvature = curvature v ∧
      LMO.connected b = (b.score.level : Rat) ∧
      48 * b.score.level ≤ curvature v ∧ curvature v ≤ 288 * b.score.level ∧
      ∃ l, Attached p l ∧ Preserved l ∧ 0 ≤ cost l ∧ cost l ≤ b.score.cost ∧
        2 * cost l ≤ 63 * b.score.level ∧ 24 * cost l ≤ 5 * curvature v ∧
        (24 * cost l = 5 * curvature v → Connector.sharp b) ∧
        ∃ m, Attached (Stability.reduce p) m ∧ Preserved m ∧ 0 ≤ cost m ∧
          4 * cost m ≤ 5 * (curvature v - 48 * b.score.level) ∧
          4 * cost m ≤ 5 * curvature v - 24 * cost l := by
  obtain ⟨b, p, h, k, f, _, low, high, _, _, _, _, _, c, words, z, t, i, j, s,
    d, rest, w₀, w₁, w₂⟩ := Raw.main r u ρ Path.S Path.T
  obtain ⟨l, a, rfl⟩ := from_picture words
  obtain ⟨m, e, rfl⟩ := from_picture rest
  exact ⟨b, p, h, k, f, low, high, l, a, preserved l, z, t, i, j, s,
    m, e, preserved m, w₀, w₁, w₂⟩

end Jones.Arborescent.Pillow.Geometry
