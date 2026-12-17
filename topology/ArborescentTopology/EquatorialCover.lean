import ArborescentTopology.EquatorialSides

/-!
# Simple connectivity of a branched double over a connected equatorial set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball Graph
attribute [local irreducible] Ball.pt hem

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}

open Holonomy

theorem sides_connected (h : BranchMap r τ K) (u : K.Nonempty)
    (k : ∀ y ∈ K, signedHeight y = 0) : IsConnected (sideOf r false ∩ sideOf r true) := by
  obtain ⟨q,c,b⟩ := hemi_section h k false
  let f := q ∘ pt 1
  have a : Continuous f := c.comp edge_embedding.continuous
  have z (x : W) (p : Boundary) (v : r x = hemi false (pt 1 p)) :
      x ∈ sideOf r false ∩ sideOf r true :=
    ⟨⟨_,v.symm⟩,⟨_,((hemi_wall p).symm.trans v.symm)⟩⟩
  have t {y : RoundThree} (l : y ∈ Set.range (hemi false)) (m : y ∈ Set.range (hemi true)) :
      ∃ p, r (f p) = y := by
    obtain ⟨x,g⟩ := l
    obtain ⟨w,j⟩ := m
    obtain ⟨_,v⟩ := hemi_eq.mp (g.trans j.symm)
    obtain ⟨p,rfl⟩ := v.resolve_left Bool.false_ne_true
    exact ⟨p,(b _).trans g⟩
  have j : sideOf r false ∩ sideOf r true = Set.range f ∪ Set.range (τ ∘ f) := by
    ext x
    constructor
    · intro l
      obtain ⟨p,g⟩ := t l.1 l.2
      exact ((h.orbit _ _).mp g.symm).imp (fun e => ⟨_,e.symm⟩) (fun e => ⟨_,e.symm⟩)
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact z _ p (b _)
    exact z _ p ((h.over _).trans (b _))
  rw [j]
  have := boundary_simple
  obtain ⟨y,g⟩ := u
  obtain ⟨p,l⟩ := t ((height_sides y).1 (k y g).le) ((height_sides y).2 (k y g).ge)
  exact IsConnected.union ⟨f p,⟨p,rfl⟩,⟨p,(h.fixed _).mp (by rwa [l])⟩⟩
    (isConnected_range a) (isConnected_range (h.continuous.comp a))

theorem equatorial_simple (h : BranchMap r τ K) (j : Standard τ)
    (u : IsConnected K) (k : ∀ y ∈ K, signedHeight y = 0) : SimplyConnectedSpace W := by
  have := (j.manifold h u.nonempty).paths
  have := side_compact h false
  have := side_compact h true
  let E := sideOf r false ∩ sideOf r true
  have : CompactSpace E :=
    isCompact_iff_compactSpace.mp ((side_closed h false).inter (side_closed h true)).isCompact
  have : ConnectedSpace E := isConnected_iff_connectedSpace.mp (sides_connected h u.nonempty k)
  let i := Set.inclusion (show E ⊆ sideOf r false from Set.inter_subset_left)
  let o := Set.inclusion (show E ⊆ sideOf r true from Set.inter_subset_right)
  have p : Joint i o Subtype.val Subtype.val := by
    refine ⟨.subtypeVal,.subtypeVal,?_⟩
    intro x y
    constructor
    · intro e
      exact ⟨⟨x.val,x.prop,by rw [e];exact y.prop⟩,rfl,Subtype.ext e.symm⟩
    rintro ⟨z,rfl,rfl⟩
    rfl
  apply Holonomy.simply_connected (j.extension h)
  intro G _ d a
  exact primitive_joint (IsEmbedding.inclusion _) (IsEmbedding.inclusion _) p (side_spans _)
    (side_trivial h u false k (a.pullback continuous_subtype_val))
    (side_trivial h u true k (a.pullback continuous_subtype_val))

end Jones.Arborescent.Pillow.Geometry.Comparison
