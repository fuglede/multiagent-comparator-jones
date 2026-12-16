import ArborescentTopology.Drawing

/-!
# Ambient isotopy on a collar

The original attaching map is H(0), and the replacement is H(1).
At depth t and time s use H(1)⁻¹ H(1-st), so that the free end is
fixed and the replacement at the other end cancels exactly.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Isotopy

open unitInterval

variable {B : Type} [TopologicalSpace B] (H : Isotopy B)

def extend (s : I) (z : I × B) : I × B :=
  (z.1, (H.atTime 1).symm (H.atTime (σ (s * z.1)) z.2))

def undo (s : I) (z : I × B) : I × B :=
  (z.1, (H.atTime (σ (s * z.1))).symm (H.atTime 1 z.2))

private theorem depth : Continuous (fun z : I × I × B => σ (z.1 * z.2.1)) := by
  apply continuous_symm.comp
  exact ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd.fst)).subtype_mk _

theorem extend_continuous : Continuous (fun z : I × I × B => H.extend z.1 z.2) :=
  continuous_snd.fst.prodMk ((H.atTime 1).symm.continuous.comp
    (H.forward.comp (depth.prodMk continuous_snd.snd)))

theorem undo_continuous : Continuous (fun z : I × I × B => H.undo z.1 z.2) :=
  continuous_snd.fst.prodMk (H.backward.comp
    (depth.prodMk ((H.atTime 1).continuous.comp continuous_snd.snd)))

def cylinder : Isotopy (I × B) where
  atTime s := {
    toFun := H.extend s
    invFun := H.undo s
    left_inv := fun z => by simp [undo, extend]
    right_inv := fun z => by simp [undo, extend]
    continuous_toFun := H.extend_continuous.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := H.undo_continuous.comp (continuous_const.prodMk continuous_id) }
  forward := H.extend_continuous
  backward := H.undo_continuous

theorem cylinder_start (z : I × B) : H.cylinder.atTime 0 z = z := by
  change H.extend 0 z = z
  simp [extend]

theorem cylinder_free (s : I) (p : B) : H.cylinder.atTime s (0, p) = (0, p) := by
  change H.extend s (0, p) = _
  simp [extend]

theorem cylinder_end (p : B) :
    H.cylinder.atTime 1 (1, p) = (1, (H.atTime 1).symm (H.atTime 0 p)) := by
  change H.extend 1 (1, p) = _
  simp [extend]

theorem cylinder_fixed {p : B} (h : ∀ s, H.atTime s p = H.atTime 0 p) (s t : I) :
    H.cylinder.atTime s (t, p) = (t, p) := by
  change H.extend s (t, p) = _
  simp only [extend, h (σ (s * t)), ← h 1, Homeomorph.symm_apply_apply]

end Jones.Arborescent.Pillow.Geometry.Isotopy
