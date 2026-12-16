import ArborescentTopology.Meridians

/-!
# Hausdorff quotients by closed equivalence relations on compact spaces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
variable {p : X → Y}

theorem closed_projection (q : IsQuotientMap p)
    (h : IsClosed {z : X × X | p z.1 = p z.2}) : IsClosedMap p := by
  intro S s
  have e : p ⁻¹' (p '' S) = Prod.fst ''
      ({z : X × X | p z.1 = p z.2} ∩ Prod.snd ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y,a,f⟩
      exact ⟨(x,y),⟨f.symm,a⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨f,a⟩,rfl⟩
    exact ⟨y,a,Eq.symm f⟩
  apply isOpen_compl_iff.mp
  apply q.isOpen_preimage.mp
  rw [Set.preimage_compl,e]
  exact ((h.inter (s.preimage continuous_snd)).isCompact.image continuous_fst).isClosed.isOpen_compl

theorem hausdorff (q : IsQuotientMap p)
    (h : IsClosed {z : X × X | p z.1 = p z.2}) : T2Space Y := by
  have f := closed_projection q h
  have c (y) : IsCompact (p ⁻¹' {y}) := by
    obtain ⟨x,rfl⟩ := q.surjective y
    exact (h.preimage (show Continuous (fun t => (t,x)) from continuous_id.prodMk continuous_const)).isCompact
  have u {y S} (e : p ⁻¹' {y} ⊆ S) : y ∈ (p '' Sᶜ)ᶜ := by
    rintro ⟨x,a,rfl⟩
    exact a (e rfl)
  constructor
  intro a b k
  have d : Disjoint (p ⁻¹' {a}) (p ⁻¹' {b}) :=
    Set.disjoint_left.mpr fun _ l r => k (Eq.trans (Eq.symm l) r)
  obtain ⟨U,V,i,j,l,r,m⟩ := SeparatedNhds.of_isCompact_isCompact (c a) (c b) d
  refine ⟨_,_,(f _ i.isClosed_compl).isOpen_compl,(f _ j.isClosed_compl).isOpen_compl,
    u l,u r,Set.disjoint_left.mpr ?_⟩
  intro y g w
  obtain ⟨x,rfl⟩ := q.surjective y
  have a : x ∈ U := by by_contra v;exact g ⟨x,v,rfl⟩
  have b : x ∈ V := by by_contra v;exact w ⟨x,v,rfl⟩
  exact Set.disjoint_left.mp m a b

end Jones.Arborescent.Pillow.Geometry.Branched
