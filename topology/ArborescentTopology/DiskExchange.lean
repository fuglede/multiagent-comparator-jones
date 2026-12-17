import ArborescentTopology.SeamStrip

/-!
# Exchanging balls with a common flat face along the Conway sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Ball Comparison Set

def rim (x : Boundary) := hemi false (pt 1 x)

structure FlatDisk (j : Plane → Boundary) (f : Space → RoundThree) : Prop where
  chart : IsOpenEmbedding f
  face : ∀ p, f (p,0) = rim (j p)
  below : ∀ z, f z ∈ body ↔ z.2 ≤ 0

def upper (f : Space → RoundThree) := cell (f ∘ flatten)

variable {j : Plane → Boundary} {f : Space → RoundThree} {K L : Set RoundThree}
  {P : Prop} {h : RoundThree ≃ₜ RoundThree} {x : RoundThree} {p : Plane}

theorem FlatDisk.tangent (d : FlatDisk j f) (b : x ∈ body) (v : x ∈ upper f) :
    x ∈ outsideCell (f ∘ flatten) ∧ x ∈ range rim := by
  obtain ⟨y,rfl⟩ := v
  obtain ⟨i,e⟩ := touches y.prop ((d.below _).mp b)
  refine ⟨(mem_outside (d.chart.comp flatten.isOpenEmbedding) _).mpr i.ge,?_⟩
  refine ⟨j y.val.1,?_⟩
  change _ = f (flatten y.val)
  rw [← d.face,show flatten y.val = (y.val.1,0) from
    (congrArg flatten e).trans (flatten_foot _)]

theorem FlatDisk.beyond (d : FlatDisk j f) : body ⊆ outsideCell (f ∘ flatten) := by
  intro x b
  have v := (eq_univ_iff_forall.mp (cells_all (f ∘ flatten)) x)
  exact v.elim (fun t => (d.tangent b t).1) id

theorem FlatDisk.on_face (d : FlatDisk j f) (u : p ∈ unit) :
    rim (j p) ∈ upper f ∩ outsideCell (f ∘ flatten) := by
  have v := d.chart.comp flatten.isOpenEmbedding
  have e : rim (j p) = (f ∘ flatten) (foot p) := by rw [Function.comp_apply,flatten_foot,d.face]
  rw [e,mem_inter_iff,upper,in_cell v,mem_outside v,foot_square u]
  exact ⟨le_rfl,le_rfl⟩

theorem FlatDisk.near (d : FlatDisk j f) (u : p ∈ unit) :
    ∀ᶠ x in 𝓝 (rim (j p)), x ∈ outsideCell (f ∘ flatten) → x ∈ body := by
  rw [← d.face]
  filter_upwards [(d.chart.isOpenMap _ narrow_open).mem_nhds
    (show f (p,0) ∈ f '' Brown.narrow from ⟨_,narrow_zero u,rfl⟩)] with x k
  obtain ⟨z,m,rfl⟩ := k
  intro b
  apply (d.below _).mpr
  apply narrow_outside m
  apply (mem_outside (d.chart.comp flatten.isOpenEmbedding) _).mp
  rwa [Function.comp_apply,flatten.apply_symm_apply]

theorem FlatDisk.joined (d : FlatDisk j f) (u : p ∈ unit)
    (t : Exchange (f ∘ flatten) K L P h) :
    body ∪ h '' body ∈ 𝓝 (rim (j p)) := by
  have w : h.symm (rim (j p)) = rim (j p) := t.symm.fixed _ (d.on_face u)
  have c : Tendsto h.symm (𝓝 (rim (j p))) (𝓝 (rim (j p))) :=
    by simpa only [w] using h.symm.continuous.tendsto (rim (j p))
  filter_upwards [d.near u,c.eventually (d.near u)] with x a b
  rcases eq_univ_iff_forall.mp (cells_all (f ∘ flatten)) x with m|m
  · exact .inr ⟨_,b ((t.symm.outside _).mpr m),h.apply_symm_apply _⟩
  exact .inl (a m)

end Jones.Arborescent.Pillow.Geometry.Brown
