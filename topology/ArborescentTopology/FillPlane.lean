import ArborescentTopology.VerticalRuns

/-!
# The compact set obtained by filling all bounded complementary regions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set Metric

variable {A H : Set Plane}

theorem connected_rim (a : IsConnected A) (s : A ⊆ H) (h : IsClosed H) (b : frontier H ⊆ A) :
    IsConnected H := by
  refine ⟨a.nonempty.mono s,isPreconnected_closed_iff.mpr ?_⟩
  intro U V u v w i j
  have t {P Q : Set Plane} (p : IsClosed P) (q : IsClosed Q) (r : H ⊆ P ∪ Q)
      (n : (H ∩ Q).Nonempty) (m : ¬(A ∩ Q).Nonempty) :
      (H ∩ (P ∩ Q)).Nonempty := by
    by_contra e
    have d : H ∩ Q = interior H \ P := by
      ext x
      constructor
      · rintro ⟨g,f⟩
        exact ⟨Classical.byContradiction fun y => m ⟨x,b (by
          rw [h.frontier_eq];exact ⟨g,y⟩),f⟩,fun l => e ⟨x,g,l,f⟩⟩
      exact fun y => ⟨interior_subset y.1,(r (interior_subset y.1)).resolve_left y.2⟩
    have k : IsClopen (H ∩ Q) := ⟨h.inter q,by rw [d];exact isOpen_interior.sdiff p⟩
    obtain ⟨x,h⟩ := a.nonempty
    exact m ⟨x,h,((k.eq_univ n).symm.subset (mem_univ x)).2⟩
  by_cases y : (A ∩ U).Nonempty
  · by_cases d : (A ∩ V).Nonempty
    · exact (isPreconnected_closed_iff.mp a.isPreconnected U V u v (s.trans w) y d).mono
        (inter_subset_inter_left _ s)
    exact t u v w j d
  rw [inter_comm U V]
  exact t v u (by rwa [union_comm]) i y

theorem outside_frame (c : IsCompact A) :
    ∃ z ∈ Aᶜ, IsCompact (connectedComponentIn Aᶜ z)ᶜ := by
  obtain ⟨b,t⟩ := (isBounded_iff_subset_closedBall (0 : Plane)).mp c.isBounded
  have h {x : Plane} (m : x ∈ A) : |x.1| ≤ b ∧ |x.2| ≤ b := by
    simpa only [mem_closedBall,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff] using t m
  let v := b+1
  let z : Plane := (v,v)
  have w : b < |v| := (lt_add_one b).trans_le (le_abs_self _)
  have e : z ∉ A := fun m => w.not_ge (h m).1
  let S := connectedComponentIn Aᶜ z
  have vertical (x : ℝ) (u : b < |x|) {p : Plane} (i : p.1 = x) (m : p ∈ S) :
      ({x} : Set ℝ) ×ˢ (univ : Set ℝ) ⊆ S := by
    rw [show S = _ from connectedComponentIn_eq m]
    exact (isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponentIn
      ⟨i,trivial⟩ (fun y d a => u.not_ge (by rw [← show y.1 = x from d.1];exact (h a).1))
  have horizontal (x : ℝ) (u : b < |x|) {p : Plane} (i : p.2 = x) (m : p ∈ S) :
      (univ : Set ℝ) ×ˢ ({x} : Set ℝ) ⊆ S := by
    rw [show S = _ from connectedComponentIn_eq m]
    exact (isPreconnected_univ.prod isPreconnected_singleton).subset_connectedComponentIn
      ⟨trivial,i⟩ (fun y d a => u.not_ge (by rw [← show y.2 = x from d.2];exact (h a).2))
  refine ⟨z,e,(isCompact_closedBall (0 : Plane) b).of_isClosed_subset
    c.isClosed.isOpen_compl.connectedComponentIn.isClosed_compl ?_⟩
  intro x m
  simp only [mem_closedBall,Prod.dist_eq,Real.dist_eq,Prod.fst_zero,Prod.snd_zero,sub_zero,max_le_iff]
  have g : z ∈ S := mem_connectedComponentIn e
  constructor
  · by_contra! p
    have l : (x.1,v) ∈ S := horizontal v w rfl g ⟨trivial,rfl⟩
    exact m (vertical (p := (x.1,v)) _ p rfl l ⟨rfl,trivial⟩)
  by_contra! p
  have l : (v,x.2) ∈ S := vertical v w rfl g ⟨rfl,trivial⟩
  exact m (horizontal (p := (v,x.2)) _ p rfl l ⟨trivial,rfl⟩)

structure Filled (A H : Set Plane) : Prop where
  inside : A ⊆ H
  compact : IsCompact H
  connected : IsConnected H
  outside : IsConnected Hᶜ
  rim : frontier H ⊆ A

theorem fill (k : IsCompact A) (c : IsConnected A) : ∃ H, Filled A H := by
  obtain ⟨z,m,h⟩ := outside_frame k
  let H := (connectedComponentIn Aᶜ z)ᶜ
  have s : A ⊆ H := subset_compl_comm.mp (connectedComponentIn_subset _ _)
  have b : frontier H ⊆ A := by
    unfold H
    rw [frontier_compl,k.isClosed.isOpen_compl.connectedComponentIn.frontier_eq]
    rintro x ⟨i,j⟩
    by_contra n
    have a := mem_connectedComponentIn (show x ∈ Aᶜ from n)
    obtain ⟨_,u,w⟩ := mem_closure_iff.mp i _ k.isClosed.isOpen_compl.connectedComponentIn a
    exact j (((connectedComponentIn_eq u).trans (connectedComponentIn_eq w).symm).subset a)
  refine ⟨H,s,h,connected_rim c s h.isClosed b,?_,b⟩
  unfold H
  rw [compl_compl]
  exact ⟨⟨z,mem_connectedComponentIn m⟩,isPreconnected_connectedComponentIn⟩

theorem avoid_rim (k : IsClosed H) (p : IsPreconnected A)
    (s : Disjoint A (frontier H)) (u : (A ∩ H).Nonempty) : A ⊆ H := by
  have t {x} (a : x ∈ A) (b : x ∈ H) : x ∈ interior H := by
    by_contra v
    exact disjoint_left.mp s a (by rw [k.frontier_eq];exact ⟨b,v⟩)
  obtain ⟨x,a,b⟩ := u
  exact (p.subset_left_of_subset_union isOpen_interior k.isOpen_compl
    (disjoint_left.mpr (fun _ m n => n (interior_subset m)))
    (fun y m => or_iff_not_imp_right.mpr (fun n => t m (not_not.mp n)))
    ⟨x,a,t a b⟩).trans interior_subset

theorem Filled.tiled {r : ℝ} (f : Filled A H) (d : 0 < r) (v : Tiled r A) : Tiled r H := by
  intro x a
  obtain ⟨i,u⟩ := tile_at d x
  by_cases b : x ∈ A
  · obtain ⟨j,l,n⟩ := v x b
    exact ⟨j,l,n.trans f.inside⟩
  have l : Insert.insert x (core r i) ⊆ closure (core r i) :=
    insert_subset (by rwa [closure_core d]) subset_closure
  have t := (core_connected d i).isPreconnected.subset_closure (subset_insert _ _) l
  have s : Disjoint (Insert.insert x (core r i)) A := by
    apply disjoint_left.mpr
    rintro y (h|h) m
    · exact b ((show y = x from h) ▸ m)
    obtain ⟨j,n,q⟩ := v y m
    exact b (q (tile_unique d h n ▸ u))
  have g := avoid_rim f.compact.isClosed t (s.mono_right f.rim) ⟨x,mem_insert ..,a⟩
  refine ⟨i,u,?_⟩
  rw [← closure_core d]
  exact closure_minimal ((subset_insert _ _).trans g) f.compact.isClosed

theorem Filled.shrink {r : ℝ} (f : Filled A H) (d : 0 < r) (v : Tiled r A) :
    Shrinkable H := (f.tiled d v).shrink d f.compact f.connected f.outside

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
