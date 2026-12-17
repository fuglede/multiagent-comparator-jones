import ArborescentTopology.AngleCuts

/-!
# Removing a leaf of the intersection graph of a compact cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

variable {R : Set (Set Plane)} {A B : Set Plane}

theorem EdgesSeparate.subset (t : EdgesSeparate R) {Q} (k : Q ⊆ R) : EdgesSeparate Q := by
  intro A a B b d j
  obtain ⟨S,h,m,l⟩ := t A (k a) B (k b) d j
  exact ⟨S,h,m,fun C c w D n => l C (k c) w D (k n)⟩

theorem EdgesSeparate.tip (t : EdgesSeparate R) (r : R.Finite) (e : R.Nonempty) :
    ∃ A ∈ R, ∃ B, ∀ C ∈ R, A ≠ C → (A ∩ C).Nonempty → C = B := by
  let V := {U : Set (Set Plane) | U ⊆ R ∧ ∃ a ∈ U, ∃ b,
    ∀ x ∈ U, ∀ y ∈ R, y ∉ U → (x ∩ y).Nonempty → x = a ∧ y = b}
  have h : V.Finite := r.powerset.subset (fun _ m => m.1)
  have w : R ∈ V := ⟨Set.Subset.rfl,e.choose,e.choose_spec,∅,fun _ _ _ a b => (b a).elim⟩
  obtain ⟨U,l⟩ := h.exists_minimal ⟨R,w⟩
  obtain ⟨s,a,j,b,v⟩ := l.prop
  have p {S : Set (Set Plane)} (g : a ∉ S) {x y : Set Plane} (z : x ∈ U ∩ S)
      (k : ∀ C ∈ R, C ∈ S → ∀ D ∈ R, D ∉ S → (C ∩ D).Nonempty → C = x ∧ D = y) :
      False := by
    have d : U ∩ S ∈ V := by
      refine ⟨Set.inter_subset_left.trans s,x,z,y,?_⟩
      intro c m q n f o
      have u : q ∈ U := by
        by_contra r
        exact g ((v c m.1 q n r o).1 ▸ m.2)
      exact k c (s m.1) m.2 q n (fun i => f ⟨u,i⟩) o
    exact g ((show U ⊆ U ∩ S from l.le_of_le d Set.inter_subset_left) j).2
  refine ⟨a,s j,b,fun C c n o => ?_⟩
  by_cases d : C ∈ U
  · obtain ⟨S,i,g,k⟩ := t _ (s j) _ c n o
    refine (p (S := Sᶜ) (y := a) (fun u => u i) (x := C) ⟨d,g⟩ ?_).elim
    intro x h z y m e u
    have q := k y m (not_not.mp e) x h z (Set.inter_comm _ _ ▸ u)
    exact ⟨q.2,q.1⟩
  exact (v a j C c d o).2

theorem prune_connected (h : IsPreconnected (A ∪ B)) (a : IsClosed A) (b : IsClosed B)
    (w : IsPreconnected (A ∩ B)) : IsPreconnected B := by
  rw [isPreconnected_closed_iff]
  intro s t u v k f g
  have l {p q : Set Plane} (c : IsClosed p) (d : IsClosed q) (j : B ⊆ p ∪ q)
      (y : (B ∩ p).Nonempty) (z : (B ∩ q).Nonempty) (t : ¬(A ∩ B ∩ q).Nonempty) :
      (B ∩ (p ∩ q)).Nonempty := by
    obtain ⟨x,_,m,n⟩ := isPreconnected_closed_iff.mp h ((B ∩ p) ∪ A) (B ∩ q)
      ((b.inter c).union a) (b.inter d) (by grind)
      (y.mono (by grind)) (z.mono (by grind))
    exact ⟨x,n.1,(m.resolve_right (fun i => t ⟨x,⟨i,n.1⟩,n.2⟩)).2,n.2⟩
  by_cases e : (A ∩ B ∩ s).Nonempty
  · by_cases d : (A ∩ B ∩ t).Nonempty
    · obtain ⟨x,i,r⟩ := isPreconnected_closed_iff.mp w s t u v (Set.inter_subset_right.trans k) e d
      exact ⟨x,i.2,r⟩
    exact l u v k f g d
  rw [Set.inter_comm s t]
  exact l v u (by rwa [Set.union_comm]) g f e

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
