import ArborescentTopology.PantsProduct

/-!
# Three product charts on the boundary of the connector
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Graph

open Topology Filter unitInterval Branched Patch SumBall Charts

attribute [local instance] Branched.two_pos

def base (t : Torus) : Band := (0,t)

theorem base_embedding : IsEmbedding base :=
  ((continuous_const.prodMk continuous_id : Continuous base).isClosedEmbedding
    fun _ _ e => congrArg Prod.snd e).isEmbedding

def inlet (i : Bool) (t : Torus) : Product :=
  product (if i then annular.bands.right (base t) else annular.bands.left (base t))

def outlet (t : Torus) : Product := product (outside t)

theorem inlet_eq (i : Bool) (t : Torus) :
    includeBase (inlet i t) = (hole i (rim t.1),t.2) := by
  have a : SumBall.scale true 0 = half := Subtype.ext (by norm_num [SumBall.scale,bit,half])
  have b : bandPoint (base t) = (contract half (rim t.1),t.2) := by rw [← a];rfl
  cases i
  · change part false (bandPoint (base t)) = _
    rw [b,part_product];rfl
  change part true (bandPoint (base t)) = _
  rw [b,part_product];rfl

theorem outlet_eq (t : Torus) : includeBase (outlet t) = (rim t.1,t.2) := outside_eq t

theorem inlet_embedding (i : Bool) : IsEmbedding (inlet i) := by
  cases i
  · exact product.isEmbedding.comp (annular.bands.left_embedding.comp base_embedding)
  exact product.isEmbedding.comp (annular.bands.right_embedding.comp base_embedding)

theorem outlet_embedding : IsEmbedding outlet := by
  have k : IsEmbedding (includeBase ∘ outlet) := by
    rw [show includeBase ∘ outlet = wall from funext outlet_eq]
    exact standard.embedding
  exact IsEmbedding.of_comp (include_embedding.continuous_iff.mpr k.continuous)
    include_embedding.continuous k

theorem inlets_apart (s t : Torus) : inlet false s ≠ inlet true t := by
  intro h
  have k := congrArg includeBase h
  rw [inlet_eq,inlet_eq,Prod.mk.injEq] at k
  exact hole_disjoint _ _ k.1

theorem outlet_apart (i : Bool) (s t : Torus) : inlet i s ≠ outlet t := by
  intro h
  have k := congrArg includeBase h
  rw [inlet_eq,outlet_eq,Prod.mk.injEq] at k
  have u := hole_inside i (rim s.1)
  rw [k.1,(rim_boundary _).mpr ⟨_,rfl⟩] at u
  exact lt_irrefl _ u

theorem outlet_left (z : Tube) :
    outlet (belt false z) = product (annular.bands.left (atWall (belt false z))) := by
  apply congrArg product
  apply pattern_embedding.injective
  rw [outside_eq]
  exact ((congrArg (part false) (band_wall _)).trans (part_end _ _)).symm

theorem outlet_right (z : Tube) :
    outlet (belt true z) = product (annular.bands.right (atWall (belt true z))) := by
  apply congrArg product
  apply pattern_embedding.injective
  rw [outside_eq]
  exact ((congrArg (part true) (band_wall _)).trans (part_end _ _)).symm

instance : CompactSpace Product := product.compactSpace

end Jones.Arborescent.Pillow.Geometry.Graph
