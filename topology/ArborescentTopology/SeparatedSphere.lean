import ArborescentTopology.CutExtension

/-!
# A simply connected side of any separating sphere in a cover with freely indecomposable group
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

open Periods Holonomy Reduced Three

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W}

def SimpleSide (W : Type) [TopologicalSpace W] :=
  ∀ {i : Boundary → W}, IsEmbedding i → ∀ {L R : Set W}, IsClosed L → IsClosed R →
    L ∪ R = Set.univ → L ∩ R = Set.range i → SimplyConnectedSpace L ∨ SimplyConnectedSpace R

theorem simple_side [PathConnectedSpace W] (h : FixedLoops W) (u : LocalExtension W) :
    SimpleSide W := by
  intro i k L R a b m n
  let l : Boundary → L := fun z => ⟨i z,Set.inter_subset_left
    (show i z ∈ L ∩ R by rw [n];exact ⟨z,rfl⟩)⟩
  let r : Boundary → R := fun z => ⟨i z,Set.inter_subset_right
    (show i z ∈ L ∩ R by rw [n];exact ⟨z,rfl⟩)⟩
  have p : IsEmbedding l := IsEmbedding.subtypeVal.of_comp_iff.mp k
  have q : IsEmbedding r := IsEmbedding.subtypeVal.of_comp_iff.mp k
  have j : Joint l r Subtype.val Subtype.val := by
    refine ⟨IsEmbedding.subtypeVal,IsEmbedding.subtypeVal,?_⟩
    intro x y
    constructor
    · intro e
      have t : x.val ∈ L ∩ R := ⟨x.prop,e.symm ▸ y.prop⟩
      rw [n] at t
      obtain ⟨z,v⟩ := t
      exact ⟨z,Subtype.ext v.symm,Subtype.ext (v.trans e).symm⟩
    rintro ⟨z,rfl,rfl⟩
    rfl
  have d : Spans (Subtype.val : L → W) (Subtype.val : R → W) := by
    intro x
    have e : x ∈ L ∪ R := by rw [m];exact trivial
    exact e.imp (fun a => ⟨⟨x,a⟩,rfl⟩) (fun b => ⟨⟨x,b⟩,rfl⟩)
  have := isCompact_iff_compactSpace.mp a.isCompact
  have := isCompact_iff_compactSpace.mp b.isCompact
  have := Comparison.boundary_simple
  have := j.connected_side d p.continuous
  have := j.exchange.connected_side d.exchange q.continuous
  exact fixed_sphere p q j d (j.cut_extension d p u Comparison.boundary_extension)
    (j.exchange.cut_extension d.exchange q u Comparison.boundary_extension) u h

theorem cover_extension_of_presentation (P : Diagram.Presentation K)
    (d : BranchMap r τ K) (j : Standard τ) : LocalExtension W := by
  obtain ⟨_,_,_,p,_,q⟩ := standard_cover P
  obtain ⟨e,_⟩ := Comparison.unique p d q j
  exact (closure_extension P).retract e.continuous e.symm.continuous e.apply_symm_apply

theorem family_sphere {n p : ℕ} (a : 0 < n) (b : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Standard τ) : SimpleSide W := by
  let P : Diagram.Presentation (Diagram.Series.knot n p) :=
    ⟨Diagram.Series.left n p,Diagram.Series.right,Screen.ambient_refl _⟩
  have := Direct.cover_paths P d j
  intro i k
  exact simple_side (Direct.family_fixed a b d j) (cover_extension_of_presentation P d j) k

end Jones.Arborescent.Pillow.Geometry.Graph
