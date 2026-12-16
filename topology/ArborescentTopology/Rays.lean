import ArborescentTopology.Annuli

/-!
# Rays in the core polygon

The level 1/2 of the gauge below is exactly the interface circle
between the rigid core and the outer annulus. Each nonzero point of
the core has a unique positive multiple on this circle.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Patch

open Topology unitInterval

def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

def size (p : Diamond) : ℝ :=
  max |p.val.2| ((|p.val.1| + 2 * |p.val.2|) / 3)

theorem size_nonneg (p : Diamond) : 0 ≤ size p :=
  (abs_nonneg _).trans (le_max_left _ _)

theorem size_inner (p : Diamond) : size p ≤ 1 / 2 ↔ Inner p := by
  rw [size, max_le_iff, Inner]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith

theorem size_zero {p : Diamond} (h : size p = 0) : p.val = (0, 0) := by
  obtain ⟨a, b⟩ := max_le_iff.mp h.le
  exact Prod.ext (abs_eq_zero.mp (by linarith [abs_nonneg p.val.1, abs_nonneg p.val.2]))
    (abs_eq_zero.mp (by linarith [abs_nonneg p.val.2]))

theorem ring_size_le (r : I) (a : Angle) :
    size (ringAt r a) ≤ 1 / 2 ↔ r ≤ half := by
  obtain ⟨z, h⟩ := polygon_onto (ringAt r a)
  have e := (ring_eq.mp ((ring_point z).trans h)).1
  rw [← h, size_inner, inner_iff, ← e]
  change 2 * (z.2.1 : ℝ) ≤ 1 ↔ (z.2.1 : ℝ) ≤ 1 / 2
  constructor <;> intro k <;> linarith

private theorem abs_pair (z : Sectors) :
    (|(polygon z).val.1|, |(polygon z).val.2|) =
      Disk.forward (z.2.1 : ℝ) (z.2.2 : ℝ) := by
  simpa only [polygon, Disk.unsigned, mag_eq, sector] using (Disk.image (valid z)).1

theorem ring_size_eq (r : I) (a : Angle) :
    size (ringAt r a) = 1 / 2 ↔ r = half := by
  obtain ⟨z, h⟩ := polygon_onto (ringAt r a)
  have e := (ring_eq.mp ((ring_point z).trans h)).1
  rw [← h, ← e, size]
  obtain ⟨x, y⟩ := Prod.mk.inj (abs_pair z)
  rw [x, y]
  simp only [Disk.clip, Subtype.ext_iff, half]
  split_ifs <;> simp only [max_def] <;> split_ifs <;> constructor <;> intro u <;> linarith

def contract (t : I) (p : Diamond) : Diamond :=
  ⟨((t : ℝ) * p.val.1, (t : ℝ) * p.val.2), by
    simp only [abs_mul, abs_of_nonneg t.prop.1]
    have h := mul_le_mul_of_nonneg_left p.prop t.prop.1
    linarith [t.prop.2]⟩

theorem contract_continuous : Continuous (fun z : I × Diamond => contract z.1 z.2) := by
  apply Continuous.subtype_mk
  fun_prop

theorem contract_one (p : Diamond) : contract 1 p = p :=
  Subtype.ext (by simp [contract])

theorem contract_size (t : I) (p : Diamond) :
    size (contract t p) = (t : ℝ) * size p := by
  simp only [size, contract, abs_mul, abs_of_nonneg t.prop.1,
    mul_max_of_nonneg _ _ t.prop.1]
  apply congrArg (max _)
  ring

theorem contract_injective {t : I} (h : (t : ℝ) ≠ 0) : Function.Injective (contract t) := by
  intro x y e
  have p := Prod.mk.inj (congrArg Subtype.val e)
  exact Subtype.ext (Prod.ext (mul_left_cancel₀ h p.1) (mul_left_cancel₀ h p.2))

theorem ray {p : Diamond} (h : 0 < size p) (e : size p ≤ 1 / 2) :
    ∃ q : Diamond, size q = 1 / 2 ∧
      contract ⟨2 * size p, by constructor <;> linarith⟩ q = p := by
  have t : 0 < 2 * size p := by linarith
  have u : |p.val.1| + 2 * |p.val.2| ≤ 3 * size p := by
    have := le_max_right |p.val.2| ((|p.val.1| + 2 * |p.val.2|) / 3)
    unfold size
    linarith
  have a : |p.val.1 / (2 * size p)| + 2 * |p.val.2 / (2 * size p)| ≤ 2 := by
    rw [abs_div, abs_div, abs_of_pos t, ← mul_div_assoc, ← add_div, div_le_iff₀ t]
    linarith
  let q : Diamond := ⟨(p.val.1 / (2 * size p), p.val.2 / (2 * size p)), a⟩
  let s : I := ⟨2 * size p, by constructor <;> linarith⟩
  have k : contract s q = p := Subtype.ext (Prod.ext (mul_div_cancel₀ _ t.ne') (mul_div_cancel₀ _ t.ne'))
  have m := contract_size s q
  rw [k] at m
  refine ⟨q, ?_, k⟩
  apply mul_left_cancel₀ t.ne'
  exact m.symm.trans (by ring)

end Jones.Arborescent.Pillow.Geometry.Patch
