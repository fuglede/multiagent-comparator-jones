import ArborescentTopology.FlatThree

/-!
# Open three-cells around the fibres of a quotient of the round sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

def view (p : RoundThree) (x : Space) := (flat p x).val

theorem view_open (p) : IsOpenEmbedding (view p) :=
  (isOpen_compl_singleton (x := p)).isOpenEmbedding_subtypeVal.comp (flat p).isOpenEmbedding

theorem view_ne (p x) : view p x ≠ p := (flat p x).prop

theorem view_onto {x p} (h : x ≠ p) : ∃ t, view p t = x :=
  ⟨(flat p).symm ⟨x,h⟩,congrArg Subtype.val ((flat p).apply_symm_apply _)⟩

variable {q : RoundThree → RoundThree} {p a b : RoundThree}

theorem puncture (c : IsQuotientMap q) (j : ∀ x, q x = q p → x = p) :
    ∃ r : Space → Space, OntoOpen r ∧ ∀ x, view (q p) (r x) = q (view p x) := by
  choose r d using fun x => view_onto (mt (j _) (view_ne p x))
  have s (x y) : r x = r y ↔ q (view p x) = q (view p y) := by
    rw [← d,← d,(view_open _).injective.eq_iff]
  refine ⟨r,⟨(view_open (q p)).toIsEmbedding.continuous_iff.mpr ?_,?_⟩,d⟩
  · rw [show view (q p) ∘ r = q ∘ view p from funext d]
    exact c.continuous.comp (view_open p).continuous
  intro U o t
  apply (view_open (q p)).isOpen_iff_image_isOpen.mpr
  rw [Set.image_image,show (fun x => view (q p) (r x)) = q ∘ view p from funext d,Set.image_comp]
  apply c.isOpen_preimage.mp
  have v : q ⁻¹' (q '' (view p '' U)) = view p '' U := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro y ⟨_,⟨x,w,rfl⟩,e⟩
    obtain ⟨z,rfl⟩ := view_onto (show y ≠ p by rintro rfl;exact view_ne _ _ (j _ e))
    exact ⟨z,t _ w _ ((s _ _).mpr e.symm),rfl⟩
  rw [v]
  exact (view_open p).isOpenMap _ o

/-- An open three-cell inside every neighborhood of the fibre over b. -/
theorem round_cell (c : IsQuotientMap q) (d : a ≠ b) (i : p ≠ a) (k : p ≠ b)
    (j : ∀ x y, q x = q y → x = y ∨ q x = a ∨ q x = b)
    {U : Set RoundThree} (u : IsOpen U) (t : ∀ x, q x = b → x ∈ U) :
    ∃ f : Space → RoundThree, IsOpenEmbedding f ∧ Set.range f ⊆ U ∧
      ∀ x, q x = b → x ∈ Set.range f := by
  obtain ⟨v,rfl⟩ := c.surjective p
  obtain ⟨x,rfl⟩ := c.surjective a
  obtain ⟨y,rfl⟩ := c.surjective b
  obtain ⟨r,m,e⟩ := puncture c (p := v) (fun l h => (j l v h).resolve_right (by rw [h];exact not_or.mpr ⟨i,k⟩))
  obtain ⟨l,rfl⟩ := view_onto (mt (congrArg q) i.symm)
  obtain ⟨n,rfl⟩ := view_onto (mt (congrArg q) k.symm)
  have s (x y) : r x = r y ↔ q (view v x) = q (view v y) := by
    rw [← e,← e,(view_open _).injective.eq_iff]
  have g (x y) (w : r x = r y) : x = y ∨ r x = r l ∨ r x = r n := by
    rw [s,s,← (view_open v).injective.eq_iff]
    exact j _ _ ((s x y).mp w)
  obtain ⟨f,o,h,z⟩ := two_fibres space_zooms space_zooms m (mt (s l n).mp d) g
    (u.preimage (view_open v).continuous) (fun x k => t _ ((s _ _).mp k))
  refine ⟨view v ∘ f,(view_open v).comp o,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact h x
  intro x w
  obtain ⟨y,rfl⟩ := view_onto (show x ≠ v by rintro rfl;exact k w)
  exact ⟨y,congrArg (view v) (z _ ((s _ _).mpr w))⟩

end Jones.Arborescent.Pillow.Geometry.Brown
