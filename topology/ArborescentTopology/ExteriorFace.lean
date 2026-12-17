import ArborescentTopology.FlattenFace

/-!
# Making the exterior of a solid torus touch the boundary of a ball along a disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Ball

variable {X : Type} [TopologicalSpace X] {i : Torus → X} {A : X → RoundThree}
  {j : Plane → Torus} {e : Space → RoundThree}

theorem face_contact (k : IsEmbedding A) (c : IsOpenEmbedding e)
    (w : ∀ p, e (p,0) = A (i (j p)))
    (d : ∀ z, e z ∈ Set.range A ↔ z.2 ≤ 0)
    (u : ∀ x, x ∉ Set.range i → Set.range A ∈ 𝓝 (A x)) :
    ∃ f, Contact j i f := by
  let a := e ∘ flatten
  have v : IsOpenEmbedding a := c.comp flatten.isOpenEmbedding
  have l (x) : A x ∈ outsideCell a := by
    rintro ⟨z,h,t⟩
    exact (ne_of_lt h) (touches (le_of_lt h) ((d _).mp ⟨x,t.symm⟩)).1
  let b := Set.codRestrict A (outsideCell a) l
  obtain ⟨g,o⟩ := outside_ball v
  let f := g ∘ b
  have near (x) (y : Set.range b ∈ 𝓝 (b x)) : Set.range f ∈ 𝓝 (f x) := by
    rw [show Set.range f = g '' Set.range b from Set.range_comp g b]
    exact g.isOpenMap.image_mem_nhds y
  have mem (z : outsideCell a) (h : z.val ∈ Set.range A) : z ∈ Set.range b := by
    obtain ⟨x,t⟩ := h
    exact ⟨x,Subtype.ext t⟩
  have t (p) : a (foot p) = A (i (j p)) := by unfold a;rw [Function.comp_apply,flatten_foot,w]
  refine ⟨f,g.isEmbedding.comp (k.codRestrict _ l),?_,?_,?_⟩
  · intro x h
    have r : A x = a (f x).val := (o (b x) (f x) h).mp rfl
    have m := (d (flatten (f x).val)).mp ⟨x,r⟩
    have n := (touches (f x).prop m).2
    exact ⟨_,k.injective (r.trans ((congrArg a n).trans (t _))),n⟩
  · intro p h
    let x : Ball := ⟨foot p,(foot_square h).le⟩
    have m : x ∈ Ball.edge := (mem_edge _).mpr ((boundary _).mp (foot_square h))
    have r : f (i (j p)) = x := (o _ x m).mpr (t _).symm
    rw [r]
    exact ⟨rfl,m⟩
  intro x h
  apply near
  rcases h with m|⟨_,⟨p,h,rfl⟩,rfl⟩
  · exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (u x m))
      (fun z hz => mem z hz)
  have y : e '' narrow ∈ 𝓝 (b (i (j p))).val := by
    change e '' narrow ∈ 𝓝 (A (i (j p)))
    rw [← w]
    exact c.isOpenMap.image_mem_nhds (narrow_open.mem_nhds (narrow_zero h))
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds y] with z n
  apply mem
  obtain ⟨q,hq,r⟩ := n
  rw [← r]
  apply (d q).mpr
  apply narrow_outside hq
  apply (mem_outside v _).mp
  change e (flatten (flatten.symm q)) ∈ _
  rw [Homeomorph.apply_symm_apply,r]
  exact z.prop

end Jones.Arborescent.Pillow.Geometry.Brown
