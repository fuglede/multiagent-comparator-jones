import ArborescentTopology.CrossingOrder

/-!
# Splitting any projected circle into upper and lower portions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram
attribute [local irreducible] Ball.pt hem

variable {K : Set RoundThree} {n : ℕ}

namespace Crossings

variable (D : Crossings K n)

theorem neighborhoods [LocallyConnectedSpace K] :
    ∃ B : Fin n → Set K, (∀ i, IsClosed (B i)) ∧ (∀ i, IsConnected (B i)) ∧
      (∀ i, D.hi i ∈ interior (B i)) ∧ ∀ i j, D.lo j ∉ B i := by
  have v (i) : (Set.range D.lo)ᶜ ∈ 𝓝 (D.hi i) :=
    (Set.finite_range D.lo).isClosed.isOpen_compl.mem_nhds
      (fun ⟨j,e⟩ => D.disjoint i j e.symm)
  choose A a b t using fun i => exists_mem_nhds_isClosed_subset (v i)
  let C i := connectedComponentIn (A i) (D.hi i)
  have f (i) : C i ∈ 𝓝 (D.hi i) := connectedComponentIn_mem_nhds (a i)
  have u (i) : IsConnected (C i) :=
    ⟨⟨D.hi i,mem_of_mem_nhds (f i)⟩,isPreconnected_connectedComponentIn⟩
  have j (i) : _root_.closure (C i) ⊆ A i :=
    closure_minimal (connectedComponentIn_subset _ _) (b i)
  exact ⟨fun i => _root_.closure (C i),fun _ => isClosed_closure,fun i => (u i).closure,
    fun i => mem_interior_iff_mem_nhds.mpr (mem_of_superset (f i) subset_closure),
    fun i k m => t i (j i m) (Set.mem_range_self k)⟩

theorem separate {U V : Set K} (l : ∀ i, D.lo i ∉ U) (t : ∀ i, D.hi i ∉ V) :
    Set.InjOn view (Subtype.val '' U) ∧ Set.InjOn view (Subtype.val '' V) ∧
    ∀ x ∈ Subtype.val '' U, ∀ y ∈ Subtype.val '' V, view x = view y →
      altitude y ≤ altitude x := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ e
    rcases D.pair x y e with rfl|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rfl
    · exact (l i b).elim
    exact (l i a).elim
  · rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ e
    rcases D.pair x y e with rfl|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rfl
    · exact (t i a).elim
    exact (t i b).elim
  rintro _ ⟨x,a,rfl⟩ _ ⟨y,b,rfl⟩ e
  rcases D.pair x y e with rfl|⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact le_rfl
  · exact (D.above i).le
  exact (l i a).elim

variable {m : ℕ}

theorem passes [CompactSpace K] [ConnectedSpace K] (r : 0 < n)
    (B : Fin m → Set K) (c : ∀ i, IsClosed (B i)) (b : ∀ i, IsConnected (B i))
    (u : ∀ i, D.hi i ∈ interior (⋃ j, B j)) (d : ∀ i, D.lo i ∉ ⋃ j, B j) :
    ∃ A : Passes K, Nonempty (A.Pieces m) := by
  let U := ⋃ j, B j
  let V := (interior U)ᶜ
  have a : IsClosed U := isClosed_iUnion_of_finite c
  have y : IsClosed V := isOpen_interior.isClosed_compl
  have f : U ∪ V = Set.univ := Set.eq_univ_of_forall fun x =>
    or_iff_not_imp_left.mpr fun k z => k (interior_subset z)
  have j : Subtype.val '' U ∪ Subtype.val '' V = K := by
    rw [← Set.image_union,f,Set.image_univ,Subtype.range_coe]
  let i : Fin n := ⟨0,r⟩
  obtain ⟨x,_,h⟩ := isPreconnected_closed_iff.mp isPreconnected_univ U V a y f.symm.subset
    ⟨D.hi i,Set.mem_univ _,interior_subset (u i)⟩
    ⟨D.lo i,Set.mem_univ _,fun z => d i (interior_subset z)⟩
  obtain ⟨p,q,s⟩ := D.separate (U := U) (V := V) d (fun i z => z (u i))
  let A : Passes K := ⟨_,_,a.isCompact.image continuous_subtype_val,
    y.isCompact.image continuous_subtype_val,j,
    ⟨x.val,⟨x,h.1,rfl⟩,x,h.2,rfl⟩,p,q,s⟩
  refine ⟨A,⟨fun i => Subtype.val '' B i,
    fun i => (b i).image _ continuous_subtype_val.continuousOn,?_⟩⟩
  intro z
  change z ∈ Subtype.val '' (⋃ j,B j) ↔ _
  rw [Set.image_iUnion,Set.mem_iUnion]

end Crossings

theorem Projection.passes (h : Projection K n) (k : IsCircle K) (r : 0 < n) :
    ∃ A : Passes K, Nonempty (A.Pieces n) := by
  obtain ⟨D⟩ := h.list
  obtain ⟨e⟩ := k
  have := Periods.angle_extension.local_paths
  have := e.locallyPathConnectedSpace
  have := e.compactSpace
  have := isConnected_iff_connectedSpace.mp (IsCircle.connected (show IsCircle K from ⟨e⟩))
  obtain ⟨B,c,b,u,d⟩ := D.neighborhoods
  exact D.passes r B c b (fun i => interior_mono (Set.subset_iUnion _ i) (u i))
    (fun i m => by obtain ⟨j,l⟩ := Set.mem_iUnion.mp m;exact d j i l)

end Jones.Arborescent.Pillow.Geometry.Screen
