import ArborescentTopology.DiskEnclosure

/-!
# Irreducibility of every standard branched cover in the example family
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {n p : ℕ} {r : W → RoundThree} {τ : W → W}

/-- Every bicollared two-sphere in any standard double cover of a member of
the family bounds an embedded closed ball with open interior. -/
theorem family_irreducible (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Charts.Standard τ) :
    Irreducible W := family_disk a k d j Grid.in_disk

theorem family_ball (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Charts.Standard τ)
    (b : Boundary → W) (t : Bicollared b) :
    ∃ f : Ball → W, IsEmbedding f ∧ IsOpen (f '' Ball.edgeᶜ) ∧ ∀ z, f (Ball.pt 1 z) = b z :=
  family_irreducible a k d j b t

end Jones.Arborescent.Pillow.Geometry.Brown
