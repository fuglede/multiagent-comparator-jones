import ArborescentTopology.WallSides

/-!
# Choosing a simply connected side of a bicollared sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Graph

variable {W : Type} [TopologicalSpace W] {b : Boundary → W} {L R : Set W}

structure Side (b : Boundary → W) (L : Set W) : Prop where
  closed : IsClosed L
  inside : Set.range b ⊆ L
  internal : IsOpen (L \ Set.range b)
  collar : CollaredSide (rimOf inside)

theorem Side.built (a : IsClosed L) (c : IsClosed R) (u : L ∪ R = Set.univ)
    (t : L ∩ R = Set.range b) (v : ∀ s : Set.range b ⊆ L, CollaredSide (rimOf s)) :
    Side b L := by
  have p := t ▸ Set.inter_subset_left (s := L) (t := R)
  have e : L \ Set.range b = Rᶜ := by
    rw [← t]
    ext x
    have d : x ∈ L ∪ R := u.symm ▸ Set.mem_univ x
    simp only [Set.mem_union] at d
    simp only [Set.mem_sdiff,Set.mem_inter_iff,Set.mem_compl_iff]
    tauto
  exact ⟨a,p,by rw [e];exact c.isOpen_compl,v p⟩

theorem Side.open_inside (v : Side b L) :
    IsOpen (Subtype.val '' (Set.range (rimOf v.inside))ᶜ : Set W) := by
  have a : Subtype.val '' (Set.range (rimOf v.inside))ᶜ = L \ Set.range b := by
    ext x
    constructor
    · rintro ⟨y,d,rfl⟩
      exact ⟨y.prop,by rintro ⟨p,h⟩;exact d ⟨p,Subtype.ext h⟩⟩
    rintro ⟨m,n⟩
    exact ⟨⟨x,m⟩,by rintro ⟨p,h⟩;exact n ⟨p,congrArg Subtype.val h⟩,rfl⟩
  rw [a]
  exact v.internal

variable [T2Space W]

theorem Bicollared.embedding (t : Bicollared b) : IsEmbedding b := by
  obtain ⟨h,v,rfl⟩ := t
  exact mid_embedding v

theorem Bicollared.divide (t : Bicollared b) (a : Vanishing W) :
    ∃ L R, Side b L ∧ Side b R ∧ L ∪ R = Set.univ ∧ L ∩ R = Set.range b := by
  obtain ⟨h,v,rfl⟩ := t
  obtain ⟨L,R,l,r,u,k,m,n⟩ := split v a
  refine ⟨L,R,Side.built l r u k (side_collar v m),
    Side.built r l ((Set.union_comm ..).trans u) ((Set.inter_comm ..).trans k) ?_,u,k⟩
  let e := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl Boundary)
  have d : mid h = mid (h ∘ e) := by
    funext p
    change h (0,p) = h (-(0:ℝ),p)
    rw [neg_zero]
  rw [d]
  apply side_collar (v.comp e.isOpenEmbedding)
  intro z
  change h (-z.1,z.2) ∈ R ↔ _
  rw [n]
  exact neg_nonneg

theorem Bicollared.simple (t : Bicollared b) (a : Vanishing W) (s : SimpleSide W) :
    ∃ L, Side b L ∧ SimplyConnectedSpace L := by
  obtain ⟨L,R,l,r,u,k⟩ := t.divide a
  rcases s t.embedding l.closed r.closed u k with m|m
  · exact ⟨L,l,m⟩
  exact ⟨R,r,m⟩

end Jones.Arborescent.Pillow.Geometry.Brown
