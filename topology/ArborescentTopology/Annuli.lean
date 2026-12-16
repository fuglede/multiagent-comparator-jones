import ArborescentTopology.AngleImports
import ArborescentTopology.Support

/-!
# The annulus in circular coordinates

Use Mathlib's additive circle with period two. Each positive strip
radius gives an embedded circle in the diamond. At zero its two
opposite angular orientations fold together.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

abbrev Angle := AddCircle (2 : ℝ)
def phase (v : ℝ) : Angle := v

theorem phase_quotient : IsOpenQuotientMap phase := QuotientAddGroup.isOpenQuotientMap_mk

theorem phase_iff {v w : ℝ} : phase v = phase w ↔ ∃ k : ℤ, v = w + 2 * k := by
  rw [← sub_eq_zero]
  change ((↑(v - w) : Angle) = 0) ↔ _
  rw [AddCircle.coe_eq_zero_iff]
  constructor <;> rintro ⟨k, h⟩ <;> refine ⟨k, ?_⟩
  · rw [zsmul_eq_mul] at h; linarith
  · rw [zsmul_eq_mul]; linarith

def stripPoint (r : I) (v : ℝ) : Support :=
  ⟨proj (column r, v), (region_iff (column_bounds r.prop).1 v).mpr (column_bounds r.prop).2⟩

def ringAt (r : I) (a : Angle) : Diamond :=
  chart.symm (stripPoint r (Function.surjInv phase_quotient.surjective a))

theorem ring_real (r : I) (v : ℝ) : chart (ringAt r (phase v)) = stripPoint r v := by
  rw [ringAt, Homeomorph.apply_symm_apply]
  obtain ⟨k, e⟩ := phase_iff.mp
    (Function.rightInverse_surjInv phase_quotient.surjective (phase v))
  rw [e]
  exact Subtype.ext (vertical (column r) v k)

theorem ring_continuous : Continuous (fun z : I × Angle => ringAt z.1 z.2) := by
  have π : IsOpenQuotientMap (Prod.map (id : I → I) phase) :=
    IsOpenQuotientMap.id.prodMap phase_quotient
  apply π.isQuotientMap.continuous_iff.mpr
  have c : Continuous (fun z : I × ℝ => stripPoint z.1 z.2) := by
    apply Continuous.subtype_mk
    apply projection.continuous.comp
    unfold column
    fun_prop
  convert chart.symm.continuous.comp c using 1
  funext z
  exact chart.eq_symm_apply.mpr (ring_real z.1 z.2)

theorem ring_point (z : Sectors) : ringAt z.2.1 (phase (angle (sector z))) = polygon z := by
  apply chart.injective
  rw [ring_real, chart, chart_exists.choose_spec]
  rfl

theorem ring_onto (p : Diamond) : ∃ r a, ringAt r a = p := by
  obtain ⟨z, rfl⟩ := polygon_onto p
  exact ⟨_, _, ring_point z⟩

theorem ring_eq {r s : I} {a b : Angle} :
    ringAt r a = ringAt s b ↔ r = s ∧ (a = b ∨ (r : ℝ) = 0 ∧ a = -b) := by
  obtain ⟨v, rfl⟩ := phase_quotient.surjective a
  obtain ⟨w, rfl⟩ := phase_quotient.surjective b
  rw [← chart.injective.eq_iff, ring_real, ring_real, Subtype.ext_iff]
  change proj (column r, v) = proj (column s, w) ↔ _
  rw [proj_eq, Strip.seams (x := (column r, v)) (y := (column s, w))
    (column_bounds r.prop).1 (column_bounds s.prop).1]
  change _ ↔ r = s ∧ (phase v = phase w ∨ (r : ℝ) = 0 ∧ phase v = phase (-w))
  rw [phase_iff, phase_iff]
  simp only [Strip.Seam, column]
  constructor
  · rintro ⟨e, k, f | ⟨h, f⟩⟩
    · exact ⟨Subtype.ext (by linarith), Or.inl ⟨k, f⟩⟩
    · exact ⟨Subtype.ext (by linarith), Or.inr
        ⟨by rcases h with h | h <;> linarith [r.prop.2], k, f⟩⟩
  · rintro ⟨rfl, ⟨k, h⟩ | ⟨e, k, h⟩⟩
    · exact ⟨rfl, k, Or.inl h⟩
    · exact ⟨rfl, k, Or.inr ⟨Or.inr (by simp [e]), h⟩⟩

theorem ring_shear (r : I) (a : Angle) :
    shear (chart (ringAt r a)).val =
      (chart (ringAt r (a + phase (Strip.rho (column r))))).val := by
  obtain ⟨v, rfl⟩ := phase_quotient.surjective a
  change _ = (chart (ringAt r (phase (v + Strip.rho (column r))))).val
  rw [ring_real, ring_real]
  exact shear_strip (column_bounds r.prop).1 v

theorem ring_opposite (r : I) (a : Angle) :
    ringAt r (a + phase 1) = turn (ringAt r a) := by
  obtain ⟨z, h⟩ := polygon_onto (ringAt r a)
  have he := ring_eq.mp ((ring_point z).trans h)
  let x := sector z
  have t : chart (turn (ringAt r a)) = chart (ringAt r (phase (angle (Disk.half x)))) := by
    rw [← h, ring_real]
    apply Subtype.ext
    rw [chart_point (x := Disk.half x) (valid z)
      (p := turn (polygon z)) (Disk.turn x).symm]
    change proj (column z.2.1, _) = proj (column r, _)
    rw [he.1]
  have e : phase (angle (Disk.half x)) = phase (angle x) + phase 1 := by
    change phase _ = phase (angle x + 1)
    apply phase_iff.mpr
    rw [angle, Disk.turn_angle, angle]
    split
    · exact ⟨0, by push_cast; ring⟩
    · exact ⟨-1, by push_cast; ring⟩
  rw [chart.injective t, e, ring_eq]
  refine ⟨rfl, ?_⟩
  rcases he.2 with m | ⟨k, m⟩
  · exact Or.inl (congrArg (· + phase 1) m.symm)
  · have one : -phase 1 = phase 1 := phase_iff.mpr ⟨-1, by push_cast; ring⟩
    exact Or.inr ⟨by rw [← he.1]; exact k, by
      change a + phase 1 = -(phase (angle (sector z)) + phase 1)
      rw [m, neg_add, neg_neg, one]⟩

end Jones.Arborescent.Pillow.Geometry.Patch
