import ArborescentTopology.DeckComponents

/-!
# Lifting small based contractions to the cyclic cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Contracts (X : Type) [TopologicalSpace X] :=
  ∀ x : X, ∀ {V : Set X}, V ∈ 𝓝 x →
    ∃ U ∈ 𝓝 x, ∃ H : I × X → X, Continuous H ∧ (∀ t, H t ∈ V) ∧
      (∀ y ∈ U, H (0,y) = y) ∧ (∀ y, H (1,y) = x) ∧ (∀ t, H (t,x) = x)

theorem lift_contracts {f : Y → X} (k : IsLocalHomeomorph f) (p : Contracts X) : Contracts Y := by
  intro y V v
  obtain ⟨e,b,t⟩ := k y
  have a : e.symm ⁻¹' V ∈ 𝓝 (e y) :=
    (e.continuousAt_symm (e.map_source b)).preimage_mem_nhds (by rw [e.left_inv b];exact v)
  obtain ⟨U,u,H,c,r,l,d,j⟩ := p (e y)
    (inter_mem (e.open_target.mem_nhds (e.map_source b)) a)
  have g : Continuous e := t ▸ k.continuous
  let L : I × Y → I × X := fun z => (z.1,e z.2)
  have s : Continuous L := continuous_fst.prodMk (g.comp continuous_snd)
  refine ⟨e.source ∩ e ⁻¹' U,inter_mem (e.open_source.mem_nhds b) (g.continuousAt.preimage_mem_nhds u),
    e.symm ∘ H ∘ L,?_,fun z => (r (L z)).2,?_,?_,?_⟩
  · exact continuous_iff_continuousAt.mpr fun z =>
      (e.continuousAt_symm (r (L z)).1).comp (f := H ∘ L) (c.comp s).continuousAt
  · exact fun z a => (congrArg e.symm (l (e z) a.2)).trans (e.left_inv a.1)
  · exact fun z => (congrArg e.symm (d (e z))).trans (e.left_inv b)
  exact fun t => (congrArg e.symm (j t)).trans (e.left_inv b)

theorem sheet_contracts [CompactSpace X] [T2Space X] (p : LocalExtension X)
    {c : Cochain X ℤ} (h : Closed c) : Contracts (Sheet c) :=
  lift_contracts (Sheet.cover h).isLocalHomeomorph p.shrink

theorem Contracts.local_paths (p : Contracts X) : LocallyPathConnectedSpace X := by
  constructor
  intro x
  rw [hasBasis_self]
  intro V v
  obtain ⟨U,u,H,c,h,a,b,_⟩ := p x v
  refine ⟨pathComponentIn V x,mem_of_superset u ?_,isPathConnected_pathComponentIn
    (mem_of_mem_nhds v),pathComponentIn_subset⟩
  intro y j
  let γ : _root_.Path y x := ⟨⟨fun t => H (t,y),
    c.comp (continuous_id.prodMk continuous_const)⟩,a y j,b y⟩
  exact ⟨γ.symm,fun t => h (σ t,y)⟩

theorem Contracts.small_loops (p : Contracts X) : Nonempty (Periods.Small X) := by
  choose U u H c _ a b r using fun x => p x univ_mem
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

end Jones.Arborescent.Pillow.Geometry.Alexander
