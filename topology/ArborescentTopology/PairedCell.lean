import ArborescentTopology.PairedFlat

/-!
# Straight charts enclosing a fibre of a collapse of sphere pairs
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

variable {q : RoundThree → RoundThree} {p a b : RoundThree}

theorem puncture_marked (c : IsQuotientMap q) {p : RoundThree}
    (j : ∀ x, q x = q p → x = p) (e : Space ≃ₜ Away p) (g : Space ≃ₜ Away (q p)) :
    ∃ r : Space → Space, OntoOpen r ∧ ∀ x, (g (r x)).val = q (e x).val := by
  let f := (e.trans (flat p).symm)
  let h := ((flat (q p)).trans g.symm)
  obtain ⟨r,m,d⟩ := puncture c j
  refine ⟨h ∘ r ∘ f,⟨h.continuous.comp (m.continuous.comp f.continuous),?_⟩,?_⟩
  · intro U u v
    rw [Set.image_comp,Set.image_comp]
    apply h.isOpenMap
    apply m.descend _ (f.isOpenMap _ u)
    rintro _ ⟨x,b,rfl⟩ y k
    obtain ⟨y,rfl⟩ := f.surjective y
    exact ⟨y,v x b y (congrArg h k),rfl⟩
  intro x
  have t := d (f x)
  simp only [f,view,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] at t
  simpa only [Function.comp_apply,h,f,Homeomorph.trans_apply,Homeomorph.apply_symm_apply] using t

theorem marked_cell (c : IsQuotientMap q) (d : a ≠ b) (i : p ≠ a) (k : p ≠ b)
    (am : a ∈ meridian) (bm : b ∈ meridian) (pm : p ∈ meridian)
    (pair : ∀ x, q x ≠ a → q x ≠ b → (q x ∈ meridian ↔ x ∈ meridian))
    (j : ∀ x y, q x = q y → x = y ∨ q x = a ∨ q x = b)
    {U : Set RoundThree} (u : IsOpen U) (t : ∀ x, q x = b → x ∈ U) :
    ∃ f : Space → RoundThree, IsOpenEmbedding f ∧ Set.range f ⊆ U ∧
      (∀ x, q x = b → x ∈ Set.range f) ∧ ∀ x, f x ∈ meridian ↔ x ∈ line := by
  obtain ⟨v,rfl⟩ := c.surjective p
  obtain ⟨x,rfl⟩ := c.surjective a
  obtain ⟨y,rfl⟩ := c.surjective b
  obtain ⟨f,fm⟩ := marked_flat ((pair v i k).mp pm)
  obtain ⟨g,gm⟩ := marked_flat pm
  let F : Space → RoundThree := Subtype.val ∘ f
  have fo : IsOpenEmbedding F := (isOpen_compl_singleton (x := v)).isOpenEmbedding_subtypeVal.comp
    f.isOpenEmbedding
  have s (w : RoundThree) (l : w ≠ v) : ∃ z, F z = w :=
    ⟨f.symm ⟨w,l⟩,congrArg Subtype.val (f.apply_symm_apply _)⟩
  obtain ⟨r,m,e⟩ := puncture_marked c
    (fun l h => (j l v h).resolve_right (by rw [h];exact not_or.mpr ⟨i,k⟩)) f g
  obtain ⟨l,rfl⟩ := s x (mt (congrArg q) i.symm)
  obtain ⟨n,rfl⟩ := s y (mt (congrArg q) k.symm)
  have eq (x y) : r x = r y ↔ q (F x) = q (F y) := by
    change _ ↔ q (f x).val = q (f y).val
    rw [← e,← e,← Subtype.ext_iff,g.injective.eq_iff]
  have fibres (x y) (w : r x = r y) : x = y ∨ r x = r l ∨ r x = r n := by
    rw [eq,eq,← fo.injective.eq_iff]
    exact j _ _ ((eq x y).mp w)
  have line_iff (z) : r z ∈ line ↔ q (F z) ∈ meridian := by rw [← gm,e];rfl
  have marked (z) (a : r z ≠ r l) (b : r z ≠ r n) : r z ∈ line ↔ z ∈ line := by
    rw [line_iff,pair _ (mt (eq _ _).mpr a) (mt (eq _ _).mpr b)]
    exact fm z
  obtain ⟨w,o,h,z,mp⟩ := two_marked line_zooms_marked line_zooms_marked m (mt (eq l n).mp d)
    ((line_iff _).mpr am) ((line_iff _).mpr bm) marked fibres
    (u.preimage fo.continuous) (fun x k => t _ ((eq _ _).mp k))
  refine ⟨F ∘ w,fo.comp o,?_,?_,fun a => (fm _).trans (mp a)⟩
  · rintro _ ⟨x,rfl⟩
    exact h x
  intro x a
  obtain ⟨y,rfl⟩ := s x (show x ≠ v by rintro rfl;exact k a)
  exact ⟨y,congrArg F (z _ ((eq _ _).mpr a))⟩

end Jones.Arborescent.Pillow.Geometry.Brown
