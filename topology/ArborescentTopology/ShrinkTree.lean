import ArborescentTopology.ShrinkRectangle

/-!
# Compressing a tree of closed rectangles by removing its leaves
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

def Shrinkable (A : Set Plane) :=
  ∀ U : Set Plane, IsOpen U → A ⊆ U → ∀ V, IsOpen V → Dense V →
    ∃ f : Plane ≃ₜ Plane, (∀ x ∉ U, f x = x) ∧ MapsTo f A V

variable {A B : Set Plane}

theorem Rect.shrink (h : Rect A) (n : (interior A).Nonempty) : Shrinkable A := by
  intro U o u V v d
  obtain ⟨p,m,b⟩ := d.exists_mem_open isOpen_interior n
  obtain ⟨_,_,_,_,w,w₁,w₂,w₃,s⟩ := rect_near (le_refl p.1) (le_refl p.2) v
    (by simpa using m)
  obtain ⟨f,w',k,_⟩ := h.compress o u (interior_subset b)
    ⟨⟨w,w₁⟩,⟨w₂,w₃⟩⟩
  exact ⟨f,w',fun x h => s (k h)⟩

theorem absorb (h : Rect A) (b : IsClosed B) (k : Shrinkable B)
    (e : Rect (A ∩ B)) (z : (A ∩ B).Nonempty) : Shrinkable (A ∪ B) := by
  intro U o u V v d
  obtain ⟨g,i,t⟩ := k U o (subset_union_right.trans u) V v d
  obtain ⟨l,r,L,R,m,n⟩ := e.near z (v.preimage g.continuous)
    (fun _ x => t x.2)
  let W := Ioo l r ×ˢ Ioo L R
  let S := U \ (B \ W)
  have w : IsOpen W := isOpen_Ioo.prod isOpen_Ioo
  have a : A ⊆ S := fun _ h => ⟨u (.inl h),fun p => p.2 (m ⟨h,p.1⟩)⟩
  obtain ⟨p,y⟩ := z
  obtain ⟨f,q,j,b'⟩ := h.compress (o.sdiff (b.sdiff w)) a y.1 (m y)
  refine ⟨f.trans g,fun x s => ?_,fun x l => ?_⟩
  · rw [Homeomorph.trans_apply,q x (fun y => s y.1),i x s]
  rcases l with h|h
  · exact n (j h)
  by_cases y : x ∈ W
  · exact n (b' y)
  rw [Homeomorph.trans_apply,q x (fun z => z.2 ⟨h,y⟩)]
  exact t h

theorem shrink_tree {R : Set (Set Plane)} (r : R.Finite)
    (b : ∀ A ∈ R, Rect A ∧ (interior A).Nonempty)
    (m : EdgesSeparate R) (c : IsConnected (⋃₀ R)) : Shrinkable (⋃₀ R) := by
  have e : R.Nonempty := by
    obtain ⟨_,A,h,_⟩ := c.nonempty
    exact ⟨A,h⟩
  obtain ⟨A,a,B,w⟩ := m.tip r e
  let Q := R \ {A}
  have j : Q ⊆ R := sdiff_subset
  have h : ⋃₀ R = A ∪ ⋃₀ Q :=
    (congrArg (fun S => ⋃₀ S) (insert_sdiff_self_of_mem a)).symm.trans (sUnion_insert _ _)
  rw [h] at c ⊢
  obtain ⟨v,n⟩ := b A a
  by_cases l : Q.Nonempty
  · have f := r.subset j
    have d : IsClosed (⋃₀ Q) := f.isClosed_sUnion (fun D y => (b D (j y)).1.compact.isClosed)
    obtain ⟨D,g⟩ := l
    have y : (⋃₀ Q).Nonempty := (b D (j g)).2.mono
      (interior_subset.trans (subset_sUnion_of_mem g))
    obtain ⟨x,_,u,p⟩ := isPreconnected_closed_iff.mp c.isPreconnected _ _
      v.compact.isClosed d Subset.rfl (n.mono (by
        intro z h
        exact ⟨.inl (interior_subset h),interior_subset h⟩))
      (y.mono (fun _ h => ⟨.inr h,h⟩))
    obtain ⟨C,t,k⟩ := p
    have same {E} (s : E ∈ Q) (o : (A ∩ E).Nonempty) : E = B :=
      w E s.1 (fun e => s.2 e.symm) o
    have i : A ∩ ⋃₀ Q = A ∩ C := by
      ext z
      constructor
      · rintro ⟨p,E,q,r⟩
        exact ⟨p,(same q ⟨z,p,r⟩).trans (same t ⟨x,u,k⟩).symm ▸ r⟩
      exact fun z => ⟨z.1,C,t,z.2⟩
    have e : Rect (A ∩ ⋃₀ Q) := by rw [i];exact v.inter (b _ t.1).1
    have s := prune_connected c.isPreconnected v.compact.isClosed d e.connected
    exact absorb v d (shrink_tree f (fun E z => b E (j z)) (m.subset j) ⟨y,s⟩) e
      ⟨x,u,C,t,k⟩
  rw [not_nonempty_iff_eq_empty.mp l,sUnion_empty,union_empty]
  exact v.shrink n
termination_by R.ncard
decreasing_by exact ncard_sdiff_singleton_lt_of_mem a r

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
