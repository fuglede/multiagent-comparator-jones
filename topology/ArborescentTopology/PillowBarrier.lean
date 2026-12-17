import ArborescentTopology.PillowMarks

/-!
# Separating the four marks away from a compact set with planar preimage
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

theorem connected_grid {V : Set Angle} (v : V ≠ univ) :
    IsConnected (V ×ˢ V)ᶜ := by
  obtain ⟨x,m⟩ := nonempty_compl.mpr v
  let S := (V ×ˢ V)ᶜ
  let C := connectedComponentIn S (x,x)
  have f (i) (t : i ∉ V) (b : (i,x) ∈ C) : ({i} : Set Angle) ×ˢ univ ⊆ C := by
    rw [show C = _ from connectedComponentIn_eq b]
    exact (isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponentIn
      ⟨rfl,trivial⟩ (fun _ a h => t ((show _ = i from a.1) ▸ h.1))
  have g (i) (t : i ∉ V) (b : (x,i) ∈ C) : univ ×ˢ ({i} : Set Angle) ⊆ C := by
    rw [show C = _ from connectedComponentIn_eq b]
    exact (isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn
      ⟨trivial,rfl⟩ (fun _ a h => t ((show _ = i from a.2) ▸ h.2))
  have y : (x,x) ∈ S := fun h => m h.1
  have z : (x,x) ∈ C := mem_connectedComponentIn y
  have w : S = C := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    rintro ⟨a,b⟩ h
    by_cases t : a ∈ V
    · exact g b (fun l => h ⟨t,l⟩) (f x m z ⟨rfl,trivial⟩) ⟨trivial,rfl⟩
    exact f a t (g x m z ⟨trivial,rfl⟩) ⟨rfl,trivial⟩
  exact ⟨⟨_,y⟩,show IsPreconnected S by rw [w];exact isPreconnected_connectedComponentIn⟩

theorem cut_chart {K : Set Torus} (k : Planar K) :
    ∃ j : Plane → Torus, IsOpenEmbedding j ∧ K ⊆ range j ∧ IsConnected (range j)ᶜ := by
  obtain ⟨a,u,d⟩ := angle_chart
  let l := Prod.map a a
  have o := u.prodMap u
  have t : Dense (range l) := by rw [show l = Prod.map a a from rfl,range_prodMap];exact d.prod d
  obtain ⟨f,m⟩ := move_planar k o.isOpen_range t
  refine ⟨f.symm ∘ l,f.symm.isOpenEmbedding.comp o,?_,?_⟩
  · intro x e
    obtain ⟨w,b⟩ := m e
    exact ⟨_,f.symm_apply_eq.mpr b⟩
  rw [range_comp,← f.symm.image_compl,show l = Prod.map a a from rfl,range_prodMap]
  apply IsConnected.image _ _ f.symm.continuous.continuousOn
  apply connected_grid
  intro e
  have b : IsCompact (univ : Set ℝ) := u.toIsEmbedding.isCompact_iff.mpr (by
    rw [image_univ,e];exact isCompact_univ)
  exact b.ne_univ rfl

def Separates (B : Set Boundary) := ∀ A : Set Boundary, IsCompact A → IsConnected A →
  Disjoint A B → (A ∩ Ball.corners).Subsingleton

theorem barrier {F : Set Boundary} (k : Planar (forget ⁻¹' F)) :
    ∃ B, IsCompact B ∧ IsConnected B ∧ Disjoint F B ∧ Separates B := by
  obtain ⟨j,o,s,c⟩ := cut_chart k
  refine ⟨forget '' (range j)ᶜ,o.isOpen_range.isClosed_compl.isCompact.image forget_continuous,
    c.image _ forget_continuous.continuousOn,?_,?_⟩
  · exact disjoint_left.mpr (by rintro _ a ⟨x,m,rfl⟩;exact m (s a))
  intro A h t b
  apply one_mark h t o.toIsEmbedding
  intro x a
  by_contra v
  exact disjoint_left.mp b a ⟨x,v,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
