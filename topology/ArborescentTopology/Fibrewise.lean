import ArborescentTopology.Symmetries

/-!
# Boundary-fixing changes of one coordinate in the double cone
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt wedge

def spanX (p : Plane) := 1 - norm p

def Rim (p : Wedge) := |p.val.1| + norm p.val.2 = 1

theorem on_edge (i : Bool) (d : Patch.Diamond) : Rim (wedgePoint (i, 1, d)) := by
  have a := (rim (wedge (wedgePoint (i, 1, d)))).mpr ⟨disk i d, (wedge_point ..).symm⟩
  have e := extent (wedgePoint (i, 1, d))
  unfold Rim
  linarith

structure Change where
  f : Plane → ℝ → ℝ
  cont : Continuous (fun w : ℝ × Plane => f w.2 w.1)
  mono : ∀ p, StrictMono (f p)
  ends : ∀ p t, |t| = spanX p → f p t = t

namespace Change

variable (C : Change)

theorem interval (p : Plane) (t : ℝ) :
    |C.f p t| + norm p ≤ 1 ↔ |t| + norm p ≤ 1 := by
  by_cases h : 0 ≤ spanX p
  · have u := C.ends p _ (abs_of_nonneg h)
    have v := C.ends p (-spanX p) (by rw [abs_neg, abs_of_nonneg h])
    rw [← le_sub_iff_add_le, ← le_sub_iff_add_le, abs_le, abs_le]
    change (-spanX p ≤ _ ∧ _ ≤ spanX p) ↔ (-spanX p ≤ t ∧ t ≤ spanX p)
    rw [← (C.mono p).le_iff_le (a := -spanX p) (b := t),
      ← (C.mono p).le_iff_le (a := t) (b := spanX p), u, v]
  unfold spanX at h
  exact iff_of_false (by linarith [abs_nonneg (C.f p t)]) (by linarith [abs_nonneg t])

def apply (p : Wedge) : Wedge :=
  ⟨(C.f p.val.2 p.val.1, p.val.2), (C.interval ..).mpr p.prop⟩

theorem continuous : Continuous C.apply :=
  ((C.cont.comp continuous_subtype_val).prodMk continuous_subtype_val.snd).subtype_mk _

theorem bijective : Function.Bijective C.apply := by
  constructor
  · rintro ⟨⟨x, p⟩, h⟩ ⟨⟨y, q⟩, k⟩ e
    simp only [apply, Subtype.ext_iff, Prod.mk.injEq] at e
    obtain ⟨e, rfl⟩ := e
    exact Subtype.ext (Prod.ext ((C.mono p).injective e) rfl)
  rintro ⟨⟨x, p⟩, h⟩
  have b : |x| ≤ spanX p := le_sub_iff_add_le.mpr h
  have l := (abs_nonneg x).trans b
  have c : Continuous (C.f p) := C.cont.comp (continuous_id.prodMk continuous_const)
  obtain ⟨v, e⟩ := intermediate_value_univ (-spanX p) (spanX p) c
    (show x ∈ Set.Icc _ _ by
      rw [C.ends p _ (abs_of_nonneg l), C.ends p _ (by rw [abs_neg, abs_of_nonneg l])]
      exact abs_le.mp b)
  have k := (C.interval p v).mp (by rw [e]; exact h)
  exact ⟨⟨(v, p), k⟩, Subtype.ext (Prod.ext e rfl)⟩

def homeo : Wedge ≃ₜ Wedge :=
  (Equiv.ofBijective _ C.bijective).toHomeomorphOfContinuousClosed
    C.continuous C.continuous.isClosedMap

theorem value (p : Wedge) :
    (C.homeo p).val = (C.f p.val.2 p.val.1, p.val.2) := rfl

theorem fixed {p : Wedge} (h : Rim p) : C.homeo p = p := by
  apply Subtype.ext
  rw [value, C.ends]
  exact eq_sub_iff_add_eq.mpr h

end Change

def exchange (p : Wedge) : Wedge :=
  ⟨(p.val.2.2, p.val.2.1, p.val.1), by
    have h := p.prop
    simp only [norm] at h ⊢
    linarith⟩

def depth : Wedge ≃ₜ Wedge where
  toFun := exchange
  invFun := exchange
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by unfold exchange; fun_prop
  continuous_invFun := by unfold exchange; fun_prop

theorem exchange_rim {p : Wedge} (h : Rim p) : Rim (depth p) := by
  change Rim (exchange p)
  simp only [Rim, exchange, norm] at h ⊢
  linarith

end Jones.Arborescent.Pillow.Geometry.Screen
