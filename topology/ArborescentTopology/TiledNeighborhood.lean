import ArborescentTopology.PlaneTiles

/-!
# Compact tiled neighborhoods and their finitely many connected components
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set Metric

variable {r : ℝ} {D H U : Set Plane}

def hits (r : ℝ) (H : Set Plane) := {i | (tile r i ∩ H).Nonempty}

theorem finite_hits (d : 0 < r) (c : IsCompact H) : (hits r H).Finite := by
  obtain ⟨b,t⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp c.isBounded
  let L := Icc ⌊-b/r-1⌋ ⌊b/r⌋
  have v : L.Finite := finite_Icc _ _
  have g {a : ℤ} {x} (u : x ∈ strip r a) (j : |x| ≤ b) : a ∈ L := by
    obtain ⟨m,n⟩ := abs_le.mp j
    refine ⟨Int.cast_le (R := ℝ) |>.mp ((Int.floor_le _).trans ?_),
      Int.le_floor.mpr ((le_div_iff₀ d).mpr (u.1.trans n))⟩
    linarith [(div_le_iff₀ d).mpr (m.trans u.2)]
  apply (v.prod v).subset
  rintro i ⟨x,a,m⟩
  have b := t m
  rw [mem_closedBall,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at b
  simp only [Prod.fst_zero,Prod.snd_zero,sub_zero] at b
  exact ⟨g a.1 b.1,g a.2 b.2⟩

theorem tiled_near (c : IsCompact D) (o : IsOpen U) (s : D ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∃ H, IsCompact H ∧ Tiled r H ∧ D ⊆ interior H ∧ H ⊆ U := by
  obtain ⟨a,p,q⟩ := c.exists_cthickening_subset_open o s
  let T := cthickening a D
  have k : IsCompact T := c.cthickening
  obtain ⟨b,m,n⟩ := k.exists_thickening_subset_open o q
  let r := b/2
  have d : 0 < r := half_pos m
  let R := tile r '' hits r T
  have g : T ⊆ ⋃₀ R := by
    intro x h
    obtain ⟨i,u⟩ := tile_at d x
    exact ⟨_,⟨i,⟨x,u,h⟩,rfl⟩,u⟩
  refine ⟨r,d,⋃₀ R,((finite_hits d k).image _).isCompact_sUnion ?_,?_,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩
    exact (tile_rect _ _).compact
  · rintro x ⟨_,⟨i,h,rfl⟩,j⟩
    exact ⟨i,j,subset_sUnion_of_mem ⟨i,h,rfl⟩⟩
  · exact (self_subset_thickening p D).trans (isOpen_thickening.subset_interior_iff.mpr
      ((thickening_subset_cthickening a D).trans g))
  rintro x ⟨_,⟨i,⟨y,j,l⟩,rfl⟩,u⟩
  exact n (mem_thickening_iff.mpr ⟨y,l,(tile_dist u j).trans_lt (half_lt_self m)⟩)

theorem Tiled.component (t : Tiled r H) (x : Plane) :
    Tiled r (connectedComponentIn H x) := by
  intro y j
  obtain ⟨i,a,b⟩ := t y (connectedComponentIn_subset H x j)
  rw [connectedComponentIn_eq j]
  exact ⟨i,a,(tile_rect _ _).connected.subset_connectedComponentIn a b⟩

theorem compact_component (c : IsCompact H) {x} (v : x ∈ H) : IsCompact (connectedComponentIn H x) := by
  have := isCompact_iff_compactSpace.mp c
  rw [connectedComponentIn_eq_image v]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem Tiled.finite_components (d : 0 < r) (k : IsCompact H) (t : Tiled r H) :
    (connectedComponentIn H '' H).Finite := by
  let z (i : Index) : Plane := (i.1*r,i.2*r)
  have f (i) : z i ∈ tile r i :=
    ⟨left_mem_Icc.mpr (strip_lt d _).le,left_mem_Icc.mpr (strip_lt d _).le⟩
  apply ((finite_hits d k).image (fun i => connectedComponentIn H (z i))).subset
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨i,a,b⟩ := t x h
  exact ⟨i,⟨x,a,h⟩,connectedComponentIn_eq ((tile_rect _ _).connected.subset_connectedComponentIn
    (f i) b a)⟩

theorem interior_component {x} (v : x ∈ interior H) :
    x ∈ interior (connectedComponentIn H x) := by
  apply isOpen_interior.connectedComponentIn.subset_interior_iff.mpr
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn v)
      ((connectedComponentIn_subset _ _).trans interior_subset)) (mem_connectedComponentIn v)

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
