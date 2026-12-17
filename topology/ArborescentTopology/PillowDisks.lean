import ArborescentTopology.SmallCell

/-!
# Disjoint disks in the pillowcase with centered branch values
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set
open Screen.Winding (point)

theorem in_unit_zero {D : Set Plane} (c : IsCompact D) :
    ∃ e : Plane ≃ₜ Plane, e 0 = 0 ∧ D ⊆ e '' unit := by
  obtain ⟨r,k⟩ := c.bddAbove_image
    (show Continuous (fun x : Plane => x.1^2+x.2^2) by fun_prop).continuousOn
  let b := |r|+1
  have p : 0 < b := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  let e : Plane ≃ₜ Plane := .smulOfNeZero b⁻¹ (inv_ne_zero p.ne')
  refine ⟨e.symm,by rw [e.symm_apply_eq];simp [e,Homeomorph.smulOfNeZero_apply],fun x d => ⟨e x,?_,e.symm_apply_apply _⟩⟩
  change (b⁻¹*x.1)^2+(b⁻¹*x.2)^2 < 1
  rw [mul_pow,mul_pow,← mul_add,inv_pow,← div_eq_inv_mul,div_lt_one (sq_pos_of_pos p)]
  have l : x.1^2+x.2^2 ≤ r := k ⟨x,d,rfl⟩
  unfold b
  nlinarith [le_abs_self r,abs_nonneg r]

theorem centered_chart {j : Plane → Boundary} (o : IsOpenEmbedding j)
    (b : (range j ∩ Ball.corners).Subsingleton)
    {A : Set Boundary} (c : IsCompact A) (s : A ⊆ range j) :
    ∃ f : Plane → Boundary, IsOpenEmbedding f ∧ range f = range j ∧ A ⊆ f '' unit ∧
      ∀ x, f x ∈ Ball.corners → x = 0 := by
  have t : ∃ w : Plane, ∀ x, j x ∈ Ball.corners → x = w := by
    by_cases v : ∃ w, j w ∈ Ball.corners
    · obtain ⟨w,h⟩ := v
      exact ⟨w,fun x d => o.injective (b ⟨⟨x,rfl⟩,d⟩ ⟨⟨w,rfl⟩,h⟩)⟩
    exact ⟨0,fun x h => (v ⟨x,h⟩).elim⟩
  obtain ⟨w,h⟩ := t
  let g : Plane ≃ₜ Plane := .addRight w
  have l : IsCompact ((j ∘ g) ⁻¹' A) := (o.comp g.isOpenEmbedding).toIsEmbedding.isCompact_iff.mpr (by
    rw [image_preimage_eq_of_subset (by rw [g.surjective.range_comp];exact s)];exact c)
  obtain ⟨e,y,m⟩ := in_unit_zero l
  let v := e.trans g
  have a : v 0 = w := by rw [Homeomorph.trans_apply,y];simp [g]
  refine ⟨j ∘ v,o.comp v.isOpenEmbedding,v.surjective.range_comp j,?_,?_⟩
  · intro x u
    obtain ⟨x,rfl⟩ := s u
    have d : g.symm x ∈ (j ∘ g) ⁻¹' A := by rw [mem_preimage,Function.comp_apply,g.apply_symm_apply];exact u
    obtain ⟨z,k,i⟩ := m d
    exact ⟨z,k,congrArg j (g.eq_symm_apply.mp i)⟩
  exact fun _ d => v.injective ((h _ d).trans a.symm)

theorem marked_chart {q : Boundary} {A U : Set Plane} (k : IsCompact A)
    (c : IsConnected A) (h : Shrinkable A)
    (b : (point q '' A ∩ Ball.corners).Subsingleton) (o : IsOpen U) (s : A ⊆ U) :
    ∃ f : Plane → Boundary, IsOpenEmbedding f ∧ range f ⊆ point q '' U ∧
      point q '' A ⊆ f '' unit ∧ ∀ x, f x ∈ Ball.corners → x = 0 := by
  have r : Ball.corners.Finite := (finite_range mark).subset (fun x a => (marked_iff x).mp a)
  let S := Ball.corners \ (point q '' A)
  have a : IsOpen (U \ (point q ⁻¹' S)) :=
    o.sdiff ((r.sdiff).isClosed.preimage (point_open q).continuous)
  obtain ⟨j,d,e,t⟩ := shrink_chart k c h a (fun x z => ⟨s z,fun g => g.2 ⟨x,z,rfl⟩⟩)
  have m : (range (point q ∘ j) ∩ Ball.corners).Subsingleton := by
    have f : range (point q ∘ j) ∩ Ball.corners ⊆ point q '' A ∩ Ball.corners := by
      rintro _ ⟨⟨x,rfl⟩,u⟩
      exact ⟨not_not.mp (fun v => (t ⟨x,rfl⟩).2 ⟨u,v⟩),u⟩
    exact fun _ a _ z => b (f a) (f z)
  obtain ⟨f,y,z,w,l⟩ := centered_chart ((point_open q).comp d) m
    (k.image (point_open q).continuous) (by rw [range_comp];exact image_mono e)
  exact ⟨f,y,by rw [z,range_comp];exact image_mono (t.trans sdiff_subset),w,l⟩

structure Disks (F : Set Boundary) (α : Type) (j : α → Plane → Boundary) : Prop where
  open_chart : ∀ i, IsOpenEmbedding (j i)
  disjoint : ∀ i k, i ≠ k → Disjoint (range (j i)) (range (j k))
  cover : ∀ x ∈ F, ∃ i, x ∈ j i '' unit
  marks : ∀ i x, j i x ∈ Ball.corners → x = 0

theorem disks {F : Set Boundary} (k : Planar (forget ⁻¹' F)) :
    ∃ (α : Type) (_ : Finite α) (j : α → Plane → Boundary), Disks F α j := by
  obtain ⟨q,R,n,d,h,w⟩ := separate_marks k
  obtain ⟨V,u,s⟩ := separate_closed n d (fun A a => (h A a).1.isClosed)
  choose j o t g l using fun A : R => marked_chart
    (h _ A.prop).1 (h _ A.prop).2.1 (h _ A.prop).2.2.1 (h _ A.prop).2.2.2
    (s A.val).1 (s A.val).2
  refine ⟨R,n.to_subtype,j,o,?_,?_,l⟩
  · intro i k a
    apply Disjoint.mono (t i) (t k)
    apply disjoint_left.mpr
    rintro _ ⟨x,b,rfl⟩ ⟨y,c,e⟩
    obtain rfl := (point_open q).injective e
    exact disjoint_left.mp (u i.prop k.prop (mt Subtype.ext a)) b c
  intro x b
  obtain ⟨A,a,y,r,rfl⟩ := w x b
  exact ⟨⟨A,a⟩,g ⟨A,a⟩ ⟨y,interior_subset r,rfl⟩⟩

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
