import ArborescentTopology.SphereBridge

/-!
# The lifted cutting sphere and both closed sides of the cut
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Comparison

open Topology Filter unitInterval Branched Periods Charts Patch

attribute [local instance] Branched.two_pos

open Three Ball SumBall Direct Graph
open ProductSphere (Surface first second on_edge pack equal invol project)
attribute [local irreducible] Ball.pt hem

variable {A B : Set Ball} {K L : Set RoundThree}

variable {d : I} {W : Type} [TopologicalSpace W] {r : W → RoundThree} {τ : W → W}

variable {W' : Type} [TopologicalSpace W'] {r' : W' → RoundThree} {τ' : W' → W'}

def sideOf (r : W → RoundThree) (i : Bool) := r ⁻¹' Set.range (hemi i)

theorem side_closed (k : BranchMap r τ K) (i : Bool) : IsClosed (sideOf r i) :=
  (isCompact_range (hemi_embed i).continuous).isClosed.preimage k.quotient.continuous

theorem side_compact [CompactSpace W] (k : BranchMap r τ K) (i : Bool) :
    CompactSpace (sideOf r i) := isCompact_iff_compactSpace.mp (side_closed k i).isCompact

omit [TopologicalSpace W] in
theorem side_spans (r : W → RoundThree) :
    Spans (Subtype.val : sideOf r false → W) (Subtype.val : sideOf r true → W) := by
  intro w
  have t := hemisphere_span (Homeomorph.refl _) (r w)
  exact t.imp (fun a => ⟨⟨w,a⟩,rfl⟩) (fun b => ⟨⟨w,b⟩,rfl⟩)

def sideDeck (k : BranchMap r τ K) (i : Bool) (x : sideOf r i) : sideOf r i :=
  ⟨τ x.val,by change r (τ x.val) ∈ Set.range (hemi i);rw [k.over];exact x.prop⟩

theorem sideDeck_continuous (k : BranchMap r τ K) (i : Bool) :
    Continuous (sideDeck k i) := (k.continuous.comp continuous_subtype_val).subtype_mk _

def median := radialSide false ∘ pt 1

theorem median_embed : IsEmbedding median := (side_embed false).comp edge_embedding

theorem median_iff (z : Surface) :
    surfaceMap z ∈ Set.range (hemi false) ∩ Set.range (hemi true) ↔ z ∈ Set.range median := by
  rw [Set.mem_inter_iff,surface_side,surface_side]
  constructor
  · rintro ⟨⟨x,rfl⟩,⟨y,e⟩⟩
    obtain ⟨p,rfl⟩ := (hemi_eq.mp (side_eq.mp e.symm)).2.resolve_left (by decide)
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨⟨_,rfl⟩,_,side_eq.mpr (hemi_wall p).symm⟩

theorem median_level {z} (h : z ∈ Set.range (hemi false) ∩ Set.range (hemi true)) :
    girth z = 1 := by
  obtain ⟨⟨x,rfl⟩,⟨y,e⟩⟩ := h
  obtain ⟨p,rfl⟩ := (hemi_eq.mp e.symm).2.resolve_left (by decide)
  rw [girth_hemi,level_pt]
  rfl

theorem median_on (d : I) (z : Boundary) : median z ∈ thick d := by
  change (d:ℝ) ≤ girth _
  rw [median_level ((median_iff _).mpr ⟨_,rfl⟩)]
  exact d.prop.2

def medianPoint (d : I) (p : Boundary) : thick d := ⟨median p,median_on d p⟩

def Bridge.middle (a : Bridge r τ d) := a.put ∘ medianPoint d

theorem Bridge.middle_embed (a : Bridge r τ d) : IsEmbedding a.middle :=
  a.embed.comp (IsEmbedding.subtypeVal.of_comp_iff.mp median_embed)

theorem Bridge.middle_over (a : Bridge r τ d) (p : Boundary) :
    r (a.middle p) = surfaceMap (median p) := a.over _

theorem Bridge.middle_iff (a : Bridge r τ d) (k : BranchMap r τ K) (x : W) :
    x ∈ sideOf r false ∩ sideOf r true ↔ x ∈ Set.range a.middle := by
  constructor
  · intro h
    obtain ⟨z,t⟩ := surface_cover.quotient.surjective (r x)
    obtain ⟨p,rfl⟩ := (median_iff z).mp (t.symm ▸ (show r x ∈ Set.range (hemi false) ∩ _ from h))
    rcases (k.orbit x _).mp (t.symm.trans (a.middle_over p).symm) with u|u
    · exact ⟨p,u.symm⟩
    obtain ⟨q,e⟩ := (median_iff (invol (median p))).mp (by rw [surface_cover.over,t];exact h)
    refine ⟨q,?_⟩
    change a.put (medianPoint d q) = _
    rw [show medianPoint d q = onThick (medianPoint d p) from Subtype.ext e,a.swap]
    exact u.symm
  rintro ⟨p,rfl⟩
  change r (a.middle p) ∈ Set.range (hemi false) ∩ Set.range (hemi true)
  rw [a.middle_over]
  exact (median_iff _).mpr ⟨_,rfl⟩

theorem Bridge.middle_belongs (a : Bridge r τ d) (i : Bool) (p : Boundary) :
    a.middle p ∈ sideOf r i := by
  change r (a.middle p) ∈ Set.range (hemi i)
  rw [a.middle_over]
  have h := (median_iff _).mpr ⟨p,rfl⟩
  cases i
  · exact h.1
  exact h.2

def Bridge.edge (a : Bridge r τ d) (i : Bool) (p : Boundary) : sideOf r i :=
  ⟨a.middle p,a.middle_belongs i p⟩

theorem Bridge.edge_embed (a : Bridge r τ d) (i : Bool) : IsEmbedding (a.edge i) :=
  IsEmbedding.subtypeVal.of_comp_iff.mp a.middle_embed

theorem Bridge.joint (a : Bridge r τ d) (k : BranchMap r τ K) :
    Joint (a.edge false) (a.edge true) Subtype.val Subtype.val := by
  refine ⟨IsEmbedding.subtypeVal,IsEmbedding.subtypeVal,?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨p,t⟩ := (a.middle_iff k x.val).mp ⟨x.prop,h.symm ▸ y.prop⟩
    exact ⟨p,Subtype.ext t.symm,Subtype.ext (h.symm.trans t.symm)⟩
  rintro ⟨p,rfl,rfl⟩
  rfl

theorem Bridge.cut [T2Space W] [CompactSpace W] [ConnectedSpace W]
    (a : Bridge r τ d) (k : BranchMap r τ K) (l : LocalExtension W) (i : Bool) :
    ConnectedSpace (sideOf r i) ∧ LocalExtension (sideOf r i) := by
  have := side_compact k false
  have := side_compact k true
  have := boundary_simple
  cases i
  · have j := a.joint k
    exact ⟨j.connected_side (side_spans _) (a.edge_embed false).continuous,
      j.cut_extension (side_spans _) (a.edge_embed false) l boundary_extension⟩
  have j := (a.joint k).exchange
  exact ⟨j.connected_side (side_spans _).exchange (a.edge_embed true).continuous,
    j.cut_extension (side_spans _).exchange (a.edge_embed true) l boundary_extension⟩

theorem Bridge.free [T2Space W] [CompactSpace W] [PathConnectedSpace W]
    (a : Bridge r τ d) (k : BranchMap r τ K) (l : LocalExtension W) (o : Boundary) :
    Nonempty (Holonomy.FreeJoin (FundamentalGroup _ (a.edge false o))
      (FundamentalGroup _ (a.edge true o)) (FundamentalGroup _ (a.middle o))) := by
  have := side_compact k false
  have := side_compact k true
  obtain ⟨_,u⟩ := a.cut k l false
  obtain ⟨_,v⟩ := a.cut k l true
  exact Holonomy.sphere_seam (a.edge_embed _) (a.edge_embed _) (a.joint k) (side_spans _)
    u v l o

end Jones.Arborescent.Pillow.Geometry.Comparison
