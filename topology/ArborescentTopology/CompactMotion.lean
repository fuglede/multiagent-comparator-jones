import ArborescentTopology.Drawing

/-!
# Families of homeomorphisms on compact Hausdorff spaces

Include the time coordinate when applying the compact-to-Hausdorff
criterion. This gives joint continuity of the inverse family.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

theorem Isotopy.of_compact {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (f : I → X → X) (c : Continuous (fun z : I × X => f z.1 z.2))
    (h : ∀ t, Function.Bijective (f t)) :
    ∃ H : Isotopy X, ∀ t x, H.atTime t x = f t x := by
  let e (t : I) := Equiv.ofBijective (f t) (h t)
  have hc (t : I) : Continuous (e t) :=
    c.comp ((continuous_const (y := t)).prodMk continuous_id)
  let u (t : I) := (e t).toHomeomorphOfContinuousClosed (hc t) (hc t).isClosedMap
  let path : I × X ≃ I × X :=
    { toFun := fun z => (z.1, e z.1 z.2)
      invFun := fun z => (z.1, (e z.1).symm z.2)
      left_inv := fun z => Prod.ext rfl ((e z.1).symm_apply_apply _)
      right_inv := fun z => Prod.ext rfl ((e z.1).apply_symm_apply _) }
  have k : Continuous path := continuous_fst.prodMk c
  let p := path.toHomeomorphOfContinuousClosed k k.isClosedMap
  exact ⟨⟨u, c, p.symm.continuous.snd⟩, fun _ _ => rfl⟩

theorem interval_surjective (f : I → I) (h : Continuous f) (a : f 0 = 0) (b : f 1 = 1) :
    Function.Surjective f := by
  intro t
  exact intermediate_value_univ 0 1 h (show t ∈ Set.Icc (f 0) (f 1) by
    rw [a, b]
    exact ⟨t.prop.1, t.prop.2⟩)

end Jones.Arborescent.Pillow.Geometry
