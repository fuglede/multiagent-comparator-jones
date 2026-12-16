import ArborescentTopology.CoverExtension

/-!
# Based local contractions, small loops and path components in the sewn spaces
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

namespace LocalExtension

theorem shrink (p : LocalExtension X) (x : X) {V : Set X} (v : V ∈ 𝓝 x) :
    ∃ U ∈ 𝓝 x, ∃ H : I × X → X, Continuous H ∧ (∀ t, H t ∈ V) ∧
      (∀ y ∈ U, H (0,y) = y) ∧ (∀ y, H (1,y) = x) ∧ (∀ t, H (t,x) = x) := by
  obtain ⟨W,w,h⟩ := p x V v
  obtain ⟨U,u,k,l⟩ := exists_mem_nhds_isClosed_subset w
  let A : Set (I × X) := {0} ×ˢ U
  let B : Set (I × X) := {1} ×ˢ Set.univ ∪ Set.univ ×ˢ {x}
  have a : IsClosed A := isClosed_singleton.prod k
  have b : IsClosed B := (isClosed_singleton.prod isClosed_univ).union
    (isClosed_univ.prod isClosed_singleton)
  have e : Set.EqOn Prod.snd (fun _ => x) (A ∩ B) := by
    rintro ⟨t,y⟩ ⟨⟨d,_⟩,⟨j,_⟩|⟨_,j⟩⟩
    · exact (zero_ne_one ((show t = 0 from d).symm.trans j)).elim
    exact j
  obtain ⟨f,c,m,n⟩ := paste a b continuous_snd.continuousOn continuousOn_const e
  have g : Set.MapsTo f (A ∪ B) W := by
    rintro z (j|j)
    · rw [m j]; exact l j.2
    rw [n j]; exact mem_of_mem_nhds w
  obtain ⟨H,d,o,t⟩ := h (a.union b) f c g
  have r {z} (j : z ∈ B) : H z = x := (t (.inr j)).trans (n j)
  exact ⟨U,u,H,d,o,fun y i => (t (.inl (show (0,y) ∈ A from ⟨rfl,i⟩))).trans (m ⟨rfl,i⟩),
    fun _ => r (.inl ⟨rfl,trivial⟩),fun _ => r (.inr ⟨trivial,rfl⟩)⟩

theorem contractible (p : LocalExtension X) : LocallyContractibleSpace X := by
  intro x V v
  obtain ⟨U,u,H,c,h,a,b,_⟩ := p.shrink x v
  have i : U ⊆ V := fun y e => a y e ▸ h (0,y)
  refine ⟨U,i,u,⟨x,mem_of_mem_nhds v⟩,⟨?_⟩⟩
  let F (z : I × U) : V := ⟨_,h (z.1,z.2.val)⟩
  have t : Continuous F :=
    (c.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  exact ⟨⟨F,t⟩,fun y => Subtype.ext (a y y.prop),fun y => Subtype.ext (b y)⟩

theorem local_paths (p : LocalExtension X) : LocallyPathConnectedSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro V v
  obtain ⟨U,u,H,c,h,a,b,_⟩ := p.shrink x v
  refine ⟨pathComponentIn V x,mem_of_superset u ?_,isPathConnected_pathComponentIn
    (mem_of_mem_nhds v),pathComponentIn_subset⟩
  intro y j
  let γ : _root_.Path y x := ⟨⟨fun t => H (t,y),
    c.comp (continuous_id.prodMk continuous_const)⟩,a y j,b y⟩
  exact ⟨γ.symm,fun t => h (σ t,y)⟩

theorem small_loops (p : LocalExtension X) : Nonempty (Small X) := by
  choose U u H c _ a b r using fun x => p.shrink x univ_mem
  refine ⟨⟨U,u,?_⟩⟩
  intro x γ m
  rw [← _root_.Path.Homotopic.Quotient.mk_refl,_root_.Path.Homotopic.Quotient.eq]
  let F (z : I × I) := H x (z.1,γ z.2)
  have t : Continuous F := (c x).comp (continuous_fst.prodMk (γ.continuous.comp continuous_snd))
  refine ⟨⟨⟨⟨F,t⟩,fun i => a x _ (m i),fun i => b x _⟩,?_⟩⟩
  intro s i j
  change H x (s,γ i) = γ i
  have d : γ i = x := by
    rcases j with h|h
    · rw [show i = 0 from h,γ.source]
    rw [show i = 1 from h,γ.target]
  rw [d,r]

end LocalExtension

end Jones.Arborescent.Pillow.Geometry.Periods
