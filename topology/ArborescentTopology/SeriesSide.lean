import ArborescentTopology.SideLift

/-!
# A planar seam intersection for one side of every bicollared sphere in an example cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph Periods Branched Holonomy Direct Charts Raw Examples

attribute [local instance] Branched.two_pos

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {b : Boundary → W} {n p : ℕ} {r : W → RoundThree} {τ : W → W}

theorem family_planar_side (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Standard τ)
    {L : Set W} (h : Side b L) (t : IsEmbedding b) [SimplyConnectedSpace L] :
    let P := splice (FamilyPoly.input n p) partner
    ∃ (e : P.Space ≃ₜ W),
      Planar ((e ∘ P.left ∘ P.l) ⁻¹' L) := by
  let P := splice (FamilyPoly.input n p) partner
  obtain ⟨_,_,_,_,u,m,_⟩ := standard_splice (FamilyPoly.input n p) partner
  obtain ⟨e,_⟩ := Comparison.unique u d m j
  have := (family_manifold a k d j).1.paths
  let i : C(Torus,W) := ⟨e ∘ P.left ∘ P.l,e.continuous.comp (P.left_continuous.comp P.a.continuous)⟩
  have v : Injects i.continuous := (homeo e).comp (splice_injections a k).2.2
  exact ⟨e,h.planar t (j.extension d) i v⟩

theorem family_planar (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Standard τ)
    (t : Bicollared b) :
    let P := splice (FamilyPoly.input n p) partner
    ∃ (e : P.Space ≃ₜ W) (L : Set W), Side b L ∧ SimplyConnectedSpace L ∧
      Planar ((e ∘ P.left ∘ P.l) ⁻¹' L) := by
  obtain ⟨L,h,z⟩ := family_side a k d j t
  obtain ⟨e,m⟩ := family_planar_side a k d j h t.embedding
  exact ⟨e,L,h,z,m⟩

end Jones.Arborescent.Pillow.Geometry.Brown
