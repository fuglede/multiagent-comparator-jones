import ArborescentTopology.PillowBarrier

/-!
# Disjoint maximal fillings of the components of a tiled plane set
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {D H U : Set Plane} {r : ℝ}

def fills (H : Set Plane) :=
  {A | ∃ x ∈ H, Filled (connectedComponentIn H x) A}

theorem finite_fills (d : 0 < r) (g : Tiled r H) (k : IsCompact H) : (fills H).Finite := by
  let S := connectedComponentIn H '' H
  have t (P) (m : P ∈ S) : ∃ A, Filled P A := by
    obtain ⟨x,h,rfl⟩ := m
    exact fill (compact_component k h) ⟨⟨x,mem_connectedComponentIn h⟩,isPreconnected_connectedComponentIn⟩
  choose! f a using t
  apply ((g.finite_components d k).image f).subset
  rintro A ⟨x,h,v⟩
  have j := a _ ⟨x,h,rfl⟩
  exact ⟨_,⟨x,h,rfl⟩,Subset.antisymm (j.minimal v.compact v.outside v.inside)
    (v.minimal j.compact j.outside j.inside)⟩

theorem maximal_disjoint (H : Set Plane) :
    {A | Maximal (· ∈ fills H) A}.PairwiseDisjoint id := by
  rintro A ⟨⟨x,h,a⟩,p⟩ B ⟨⟨y,k,b⟩,q⟩ n
  by_contra v
  obtain ⟨z,m,l⟩ := not_disjoint_iff.mp v
  have t : Disjoint (connectedComponentIn H x) (connectedComponentIn H y) := by
    by_contra w
    obtain ⟨u,i,j⟩ := not_disjoint_iff.mp w
    rw [connectedComponentIn_eq i] at a
    rw [connectedComponentIn_eq j] at b
    exact n (Subset.antisymm (a.minimal b.compact b.outside b.inside)
      (b.minimal a.compact a.outside a.inside))
  have c : IsConnected (connectedComponentIn H x) :=
    ⟨⟨x,mem_connectedComponentIn h⟩,isPreconnected_connectedComponentIn⟩
  rcases nesting a b c t ⟨z,m,l⟩ with e|e
  · exact n (le_antisymm e (p ⟨y,k,b⟩ e))
  exact n (le_antisymm (q ⟨x,h,a⟩ e) e)

theorem outer_tiles (k : IsCompact D) (o : IsOpen U) (s : D ⊆ U) :
    ∃ R : Set (Set Plane), R.Finite ∧ R.PairwiseDisjoint id ∧
      (∀ A ∈ R, IsCompact A ∧ IsConnected A ∧ Shrinkable A ∧ frontier A ⊆ U) ∧
      ∀ x ∈ D, ∃ A ∈ R, x ∈ interior A := by
  obtain ⟨r,d,H,h,t,j,m⟩ := tiled_near k o s
  have n := finite_fills d t h
  refine ⟨_,n.subset (show {A | Maximal (· ∈ fills H) A} ⊆ fills H from fun _ z => z.1),
    maximal_disjoint H,?_,?_⟩
  · rintro A ⟨⟨x,_,a⟩,_⟩
    exact ⟨a.compact,a.connected,a.shrink d (t.component x),
      a.rim.trans ((connectedComponentIn_subset _ _).trans m)⟩
  intro x a
  have b := interior_subset (j a)
  obtain ⟨A,u⟩ := fill (compact_component h b)
    ⟨⟨x,mem_connectedComponentIn b⟩,isPreconnected_connectedComponentIn⟩
  obtain ⟨B,e,l⟩ := n.exists_le_maximal (show A ∈ fills H from ⟨x,b,u⟩)
  exact ⟨B,l,interior_mono (u.inside.trans e) (interior_component (j a))⟩

theorem separate_closed {Y : Type} [TopologicalSpace Y] [NormalSpace Y]
    {R : Set (Set Y)} (h : R.Finite) (d : R.PairwiseDisjoint id) (c : ∀ A ∈ R, IsClosed A) :
    ∃ V : Set Y → Set Y, R.PairwiseDisjoint V ∧ ∀ A, IsOpen (V A) ∧ A ⊆ V A := by
  have t : R.PairwiseDisjoint (𝓝ˢ ·) :=
    fun A a B b v => disjoint_nhdsSet_nhdsSet (c A a) (c B b) (d a b v)
  obtain ⟨V,u,w⟩ := t.exists_mem_filter_basis h hasBasis_nhdsSet
  exact ⟨V,w,u⟩

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
