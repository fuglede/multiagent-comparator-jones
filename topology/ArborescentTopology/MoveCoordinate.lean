import ArborescentTopology.CollapseInterval

/-!
# A coordinate compression supported in an open rectangle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown.Grid

open Topology Filter unitInterval Branched Patch Screen.Winding

attribute [local instance] Branched.two_pos

open Set

variable {a b c l r d e L R : ℝ}

theorem compact_support {f : Plane → Plane} {S T : Set Plane}
    (k : IsCompact S) (o : IsOpen T) (s : T ⊆ S) (h : ∀ x ∉ T, f x = x) (c : Continuous f) :
    IsClosedMap f := by
  intro V v
  have e : f '' V = f '' (V ∩ S) ∪ V ∩ Tᶜ := by
    ext x
    constructor
    · rintro ⟨y,b,rfl⟩
      by_cases w : y ∈ T
      · exact .inl ⟨y,⟨b,s w⟩,rfl⟩
      exact .inr (by rw [h _ w];exact ⟨b,w⟩)
    rintro (⟨y,b,rfl⟩|⟨b,w⟩)
    · exact ⟨_,b.1,rfl⟩
    exact ⟨_,b,h x w⟩
  rw [e]
  exact ((k.inter_left v).image c).isClosed.union (v.inter o.isClosed_compl)

theorem move_fst (p : l < a) (q : c ∈ Icc a b) (t : b < r)
    (j : L < d) (k : e < R) {V : Set ℝ} (o : IsOpen V) (m : c ∈ V) :
    ∃ f : Plane ≃ₜ Plane, (∀ x ∉ Ioo l r ×ˢ Ioo L R, f x = x) ∧
      (∀ x ∈ Icc a b ×ˢ Icc d e, (f x).1 ∈ V) ∧
      ∀ x, (f x).1 ∈ uIcc x.1 c ∧ (f x).2 = x.2 := by
  obtain ⟨g,w,s,u,y,z,h⟩ := interpolate_interval p q t o m
  have ab : Disjoint (Ioo L R)ᶜ (Icc d e) := disjoint_left.mpr
    (fun _ n l => n ⟨j.trans_le l.1,l.2.trans_lt k⟩)
  obtain ⟨v,B,C,D⟩ := exists_continuous_zero_one_of_isClosed isOpen_Ioo.isClosed_compl
    isClosed_Icc ab
  let f (x : Plane) := (g (v x.2) x.1,x.2)
  have i : Continuous f := (w.comp ((v.continuous.comp continuous_snd).prodMk
    continuous_fst)).prodMk continuous_snd
  have n (x) (m : x ∉ Ioo l r ×ˢ Ioo L R) : f x = x := by
    refine Prod.ext ?_ rfl
    change g (v x.2) x.1 = x.1
    by_cases b : x.2 ∈ Ioo L R
    · exact y _ _ (fun t => m ⟨t,b⟩)
    rw [show v x.2 = 0 from B b,z]
  have F : Function.Bijective f := by
    constructor
    · rintro ⟨x,a⟩ ⟨y,b⟩ e
      obtain ⟨h,rfl⟩ := Prod.mk.inj e
      exact Prod.ext ((s _ (D a)).injective h) rfl
    rintro ⟨x,b⟩
    by_cases m : x ∈ Ioo l r
    · have h : Continuous (g (v b)) := w.comp (continuous_const.prodMk continuous_id)
      obtain ⟨z,_,e⟩ := intermediate_value_Icc (m.1.trans m.2).le h.continuousOn
        (show x ∈ Icc (g (v b) l) (g (v b) r) by
          rw [y _ _ (by simp),y _ _ (by simp)];exact ⟨m.1.le,m.2.le⟩)
      exact ⟨(z,b),Prod.ext e rfl⟩
    exact ⟨_,n (x,b) (fun d => m d.1)⟩
  have K : IsClosedMap f := compact_support (isCompact_Icc.prod isCompact_Icc)
    (isOpen_Ioo.prod isOpen_Ioo) (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) n i
  refine ⟨(Equiv.ofBijective f F).toHomeomorphOfContinuousClosed i K,n,?_,
    fun x => ⟨h _ (D _) _,rfl⟩⟩
  intro x a
  change g (v x.2) x.1 ∈ V
  rw [show v x.2 = 1 from C a.2]
  exact u _ a.1

end Jones.Arborescent.Pillow.Geometry.Brown.Grid
