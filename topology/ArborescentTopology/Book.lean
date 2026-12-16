import ArborescentTopology.Joining

/-!
# Disk pages in the three-sphere for the numerator pairing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Three

def side (i : Bool) (x : Ball) : Model :=
  if i then hem true (Ball.coneMap reflect x) else hem false x

theorem side_continuous (i : Bool) : Continuous (side i) := by
  cases i
  · exact hem_continuous false
  · exact (hem_continuous true).comp (Ball.coneMap reflect).continuous

def along (i : Bool) (s : I) := if i then σ s else s

theorem side_slice (i : Bool) (s : I) (d : Diamond) :
    side i (slice s d) = hem i (slice (along i s) d) := by
  cases i
  · rfl
  · simp [side, along, reflect_slice]

theorem side_onto (p : Model) : ∃ i x, side i x = p := by
  obtain ⟨⟨i, x⟩, rfl⟩ := stitch_onto p
  cases i
  · exact ⟨false, x, rfl⟩
  obtain ⟨y, rfl⟩ := (Ball.coneMap reflect).surjective x
  exact ⟨true, y, rfl⟩

def cyclic (s t : I) := s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

private theorem cycle_iff (i j : Bool) (s t : I) :
    cyclic (scale i s) (scale j t) ↔
    along i s = along j t ∧ (i = j ∨ along i s = 0 ∨ along i s = 1) := by
  have a := s.prop.1
  have b := t.prop.1
  have c := s.prop.2
  have d := t.prop.2
  have z : ((0 : I) : ℝ) = 0 := rfl
  have o : ((1 : I) : ℝ) = 1 := rfl
  cases i <;> cases j <;> simp only [cyclic, scale, bit, along, Subtype.ext_iff, coe_symm_eq,
    Bool.false_eq_true, ite_false, ite_true, z, o] <;> grind

attribute [local irreducible] Ball.pt side hem slice

theorem side_eq {i j : Bool} {s t : I} {d e : Diamond} :
    side i (slice s d) = side j (slice t e) ↔
      d = e ∧ (cyclic (scale i s) (scale j t) ∨ norm d.val = 1) := by
  rw [side_slice, side_slice, hem_eq, slice_eq, slice_boundary, cycle_iff]
  tauto

def spread (z : Params) : I × Diamond := (scale z.1 z.2.1, z.2.2)

theorem spread_onto : Function.Surjective spread := by
  rintro ⟨s, d⟩
  obtain ⟨i, t, rfl⟩ := scale_onto s
  exact ⟨(i, t, d), rfl⟩

theorem spread_quotient : IsQuotientMap spread :=
  .of_surjective_continuous spread_onto (continuous_prod_of_discrete_left.mpr
    (fun i => ((scale_continuous i).comp continuous_fst).prodMk continuous_snd))

private def pickPage := Function.surjInv spread_onto

def page (u : I) (d : Diamond) :=
  side (pickPage (u, d)).1 (slice (pickPage (u, d)).2.1 (pickPage (u, d)).2.2)

theorem page_scale (i : Bool) (s : I) (d : Diamond) :
    page (scale i s) d = side i (slice s d) := by
  have h := Function.rightInverse_surjInv spread_onto (scale i s, d)
  obtain ⟨a, b⟩ := Prod.mk.inj h
  exact side_eq.mpr ⟨b, Or.inl (Or.inl a)⟩

theorem page_eq {s t : I} {d e : Diamond} :
    page s d = page t e ↔ d = e ∧ (cyclic s t ∨ norm d.val = 1) := by
  obtain ⟨i, s, rfl⟩ := scale_onto s
  obtain ⟨j, t, rfl⟩ := scale_onto t
  rw [page_scale, page_scale, side_eq]

theorem page_continuous : Continuous (fun z : I × Diamond => page z.1 z.2) := by
  apply spread_quotient.continuous_iff.mpr
  simp only [Function.comp_def, spread, page_scale]
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (side_continuous i).comp slice_continuous

theorem page_onto : Function.Surjective (fun z : I × Diamond => page z.1 z.2) := by
  intro p
  obtain ⟨i, x, rfl⟩ := side_onto p
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  exact ⟨(scale i s, d), page_scale ..⟩

theorem page_quotient : IsQuotientMap (fun z : I × Diamond => page z.1 z.2) :=
  .of_surjective_continuous page_onto page_continuous

end Jones.Arborescent.Pillow.Geometry.SumBall
