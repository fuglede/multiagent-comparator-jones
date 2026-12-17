import ArborescentTopology.FiveProduct

/-!
# Computing the group of an embedded signed sum without a supplied Conway presentation
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Holonomy Extremal Raw.Laurent

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [T2Space W]
    {K : Set RoundThree} {r : W → RoundThree} {τ : W → W} {ρ : Marks}
    {z : Jones.Arborescent.Tree.Presentation} {p : Assembly.Picture z}

def ProductCover (K : Set RoundThree) (n : ℤ) :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
      (r : W → RoundThree) (τ : W → W),
    BranchMap r τ K ∧ Standard τ ∧ LocalExtension W ∧ ∀ x : W, FiveProduct (FundamentalGroup W x) n

variable {m n : ℤ} {A B : Set Ball}

theorem ProductCover.group (h : ProductCover K n) (d : BranchMap r τ K) (j : Standard τ)
    (x : W) : FiveProduct (FundamentalGroup W x) n := by
  obtain ⟨_,_,_,_,_,_,g,u,_,f⟩ := h
  obtain ⟨e,_⟩ := Comparison.unique d g j u
  obtain ⟨b⟩ := Alexander.loop_equivalence e x
  exact .iso b (f _)

theorem ProductCover.uncap (h : ProductCover (closeCap A) n) (a : Collared A) :
    ∃ U : Piece A, Axial U.cover ∧ LocalExtension U.X := by
  obtain ⟨_,_,_,_,_,_,g,u,l,_⟩ := h
  exact Comparison.uncap a g u l

theorem product_empty (h : Unknotted K) : ProductCover K 0 := by
  obtain ⟨F,k⟩ := axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  obtain ⟨_,d,_⟩ := presented_cover standard F.cover (h.trans Trimming.empty.symm)
  have j := standard_axial.close k
  have := Graph.simple_of_round (Comparison.sphere_of_unknot d j h)
  exact ⟨_,_,inferInstance,inferInstance,_,_,d,j,
    cover_extension (filling_match _ _) solid_extension solid_extension torus_extension,
    fun _ => .empty inferInstance⟩

theorem product_single (h : Factor K) : ProductCover K 1 := by
  obtain ⟨_,_,P,_⟩ := ten_tiles h
  obtain ⟨_,_,_,d,_,j⟩ := standard_cover P
  refine ⟨_,_,inferInstance,inferInstance,_,_,d,j,closure_extension P,fun x => ?_⟩
  obtain ⟨e⟩ := (factor_group_iff P d j x).mp h
  exact .single e

theorem product_join (a : Collared A) (b : Collared B) (h : Ambient K (closeCap (join A B)))
    (f : ProductCover (closeCap A) m) (g : ProductCover (closeCap B) n) :
    ProductCover K (m+n) := by
  obtain ⟨U,p,s⟩ := f.uncap a
  obtain ⟨V,q,t⟩ := g.uncap b
  obtain ⟨F,k⟩ := axial_cap (v := ⟨0,1⟩) ⟨0,1,rfl⟩
  let T := horizontal_sum U.cover V.cover
  let P := filling T F.cover
  obtain ⟨_,d,_⟩ := presented_cover T F.cover h
  have J := (p.sum q).close k
  have l := cover_extension (filling_match T F.cover)
    (cover_extension (attach_match U.cover V.cover) s t tube_extension)
    solid_extension torus_extension
  refine ⟨P.Space,_,inferInstance,inferInstance,_,_,d,J,l,fun x => ?_⟩
  have := l.local_paths
  have := filling_connected T F.cover
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.Space)
  obtain ⟨z⟩ := vertical_product s t U.cover V.cover F
  exact .iso (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x _)
    (.join z (f.group (round_cover U.cover F.cover) (p.close k) _)
      (g.group (round_cover V.cover F.cover) (q.close k) _))

theorem sum_cover (h : Sum235 K n) : ProductCover K n := by
  induction h with
  | empty u => exact product_empty u
  | single v => exact product_single v
  | cut a b h _ _ l r => exact product_join a b h l r

end Jones.Arborescent.Pillow.Geometry.Direct
