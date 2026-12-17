import ArborescentTopology.ProjectFill

/-!
# Projecting a supported motion from the plane to the torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {H : Set Plane} {B V : Set Torus}

theorem injective_near (k : IsCompact H) (i : InjOn wrap H) :
    ∃ U, IsOpen U ∧ H ⊆ U ∧ InjOn wrap U := by
  let R := {z : Plane × Plane | wrap z.1 = wrap z.2 → z.1 = z.2}
  have o : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    rintro ⟨x,y⟩ h
    by_cases v : wrap x = wrap y
    · obtain rfl : x = y := h v
      have g : IsLocallyInjective wrap :=
        (Charts.local_prod circle_cover.isLocalHomeomorph circle_cover.isLocalHomeomorph).isLocallyInjective
      obtain ⟨U,u,p,a⟩ := g x
      exact mem_of_superset ((u.prod u).mem_nhds (show (x,x) ∈ U ×ˢ U from ⟨p,p⟩))
        (fun _ z => a z.1 z.2)
    exact mem_of_superset ((isOpen_ne_fun (wrap_quotient.continuous.comp continuous_fst)
      (wrap_quotient.continuous.comp continuous_snd)).mem_nhds v) (fun _ e z => (e z).elim)
  obtain ⟨U,W,u,w,m,n,t⟩ := generalized_tube_lemma k k o (fun _ h => i h.1 h.2)
  exact ⟨_,u.inter w,subset_inter m n,fun x a y b => t (show (x,y) ∈ U ×ˢ W from ⟨a.1,b.2⟩)⟩

theorem project_motion (k : IsCompact H) (i : InjOn wrap H)
    (h : Plane ≃ₜ Plane) (s : ∀ x ∉ interior H, h x = x) :
    ∃ f : Torus ≃ₜ Torus, (∀ x ∈ H, f (wrap x) = wrap (h x)) ∧ ∀ x ∉ wrap '' H, f x = x := by
  have := isCompact_iff_compactSpace.mp k
  let j := H.domRestrict wrap
  let f := Function.extend j (fun p => wrap (h p.val)) id
  have a (x) (m : x ∈ H) : f (wrap x) = wrap (h x) :=
    (injOn_iff_injective.mp i).extend_apply _ _ ⟨x,m⟩
  have b (x) (m : x ∉ wrap '' H) : f x = x :=
    Function.extend_apply' _ _ _ (by change x ∉ range j;unfold j;rwa [range_domRestrict])
  have v : EqOn f id (wrap '' interior H)ᶜ := by
    intro x u
    by_cases w : x ∈ wrap '' H
    · obtain ⟨x,l,rfl⟩ := w
      exact (a x l).trans (congrArg wrap (s x (fun p => u ⟨x,p,rfl⟩)))
    exact b _ w
  have c : ContinuousOn f (wrap '' H) := by
    rw [← range_domRestrict]
    refine on_range (wrap_quotient.continuous.comp continuous_subtype_val) ?_
    rw [show f ∘ j = fun x => wrap (h x.val) from funext (fun x => a x.val x.prop)]
    exact wrap_quotient.continuous.comp (h.continuous.comp continuous_subtype_val)
  have p := c.union_of_isClosed (continuous_id.continuousOn.congr v)
    (k.image wrap_quotient.continuous).isClosed
    (wrap_quotient.isOpenMap _ isOpen_interior).isClosed_compl
  rw [show wrap '' H ∪ (wrap '' interior H)ᶜ = univ from
    eq_univ_of_forall (fun _ => or_iff_not_imp_right.mpr
      fun u => image_mono interior_subset (not_not.mp u)),continuousOn_univ] at p
  have t {x} (m : x ∈ H) : h x ∈ H := by
    by_contra v
    have e : h x = x := h.injective (s _ (fun n => v (interior_subset n)))
    exact v (by rwa [e])
  have d : Function.Bijective f := by
    constructor
    · intro x y g
      by_cases m : x ∈ wrap '' H
      · obtain ⟨x,e,rfl⟩ := m
        rw [a _ e] at g
        by_cases n : y ∈ wrap '' H
        · obtain ⟨y,z,rfl⟩ := n
          rw [a _ z] at g
          exact congrArg wrap (h.injective (i (t e) (t z) g))
        exact (n ⟨_,t e,g.trans (b y n)⟩).elim
      rw [b x m] at g
      by_cases n : y ∈ wrap '' H
      · obtain ⟨y,e,rfl⟩ := n
        exact (m ⟨_,t e,(a y e).symm.trans g.symm⟩).elim
      exact g.trans (b y n)
    intro x
    by_cases m : x ∈ wrap '' H
    · obtain ⟨y,e,rfl⟩ := m
      have w : h.symm y ∈ H := by
        by_contra q
        exact q ((h.apply_symm_apply y).symm.trans (s _ (fun n => q (interior_subset n))) ▸ e)
      exact ⟨_,(a _ w).trans (congrArg wrap (h.apply_symm_apply _))⟩
    exact ⟨x,b x m⟩
  exact ⟨(Equiv.ofBijective f d).toHomeomorphOfContinuousClosed p p.isClosedMap,a,b⟩

theorem project_shrink (k : IsCompact H) (i : InjOn wrap H) (s : Shrinkable H)
    (b : IsClosed B) (d : Disjoint (wrap '' H) B) (u : IsOpen V) (q : Dense V) :
    ∃ f : Torus ≃ₜ Torus, MapsTo f (wrap '' H) V ∧ ∀ x ∈ B, f x = x := by
  obtain ⟨U,o,m,j⟩ := injective_near k i
  have a : H ⊆ wrap ⁻¹' Bᶜ := fun x h => disjoint_left.mp d ⟨x,h,rfl⟩
  obtain ⟨r,p,t⟩ := k.exists_cthickening_subset_open
    (o.inter (b.isOpen_compl.preimage wrap_quotient.continuous)) (subset_inter m a)
  have l : H ⊆ interior (Metric.cthickening r H) :=
    (Metric.self_subset_thickening p H).trans (Metric.isOpen_thickening.subset_interior_iff.mpr
      (Metric.thickening_subset_cthickening _ _))
  obtain ⟨g,e,w⟩ := s _ isOpen_interior l _ (u.preimage wrap_quotient.continuous)
    (q.preimage wrap_quotient.isOpenMap)
  obtain ⟨f,y,z⟩ := project_motion k.cthickening (j.mono (t.trans inter_subset_left)) g e
  refine ⟨f,?_,fun x h => z x ?_⟩
  · rintro _ ⟨x,h,rfl⟩
    rw [y _ (interior_subset (l h))]
    exact w h
  rintro ⟨x,n,rfl⟩
  exact (t n).2 h

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
