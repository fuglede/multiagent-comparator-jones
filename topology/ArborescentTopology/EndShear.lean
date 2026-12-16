import ArborescentTopology.EndDisks

/-!
# Concentrating a shear on a single attaching disk

The shift at u varies from n u to n min(1,max(0,4u-2)). The integer n is
signed. Both end circles keep their images throughout the isotopy.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

private def distY (n : ℤ) (t : I) (u : ℝ) :=
  n * ((1 - (t : ℝ)) * u + t * min 1 (max 0 (4*u - 2)))

private theorem distY_zero (n : ℤ) (t : I) : distY n t 0 = 0 := by norm_num [distY]
private theorem distY_one (n : ℤ) (t : I) : distY n t 1 = n := by norm_num [distY]

private def coordOf (p : Boundary) := (Strip.onto periods p).choose

def motion (n : ℤ) (t : I) (p : Boundary) :=
  proj ((coordOf p).1, (coordOf p).2 + distY n t (coordOf p).1)

theorem motion_proj (n : ℤ) (t : I) {u : ℝ} (h : Strip.interval u) (v : ℝ) :
    motion n t (proj (u, v)) = proj (u, v + distY n t u) := by
  let z := coordOf (proj (u, v))
  have a : Strip.interval z.1 ∧ proj z = proj (u, v) := (Strip.onto periods _).choose_spec
  obtain ⟨e, k, b | ⟨c, b⟩⟩ := (Strip.seams a.1 h).mp (proj_eq.mp a.2)
  all_goals
    change z.1 = u at e
    apply proj_eq.mpr
    apply (Strip.seams (x := (z.1, z.2 + distY n t z.1))
      (y := (u, v + distY n t u)) a.1 h).mpr
    refine ⟨e, ?_⟩
  · exact ⟨k, Or.inl (by change z.2 + distY n t z.1 = _; rw [e]; dsimp at *; linarith)⟩
  rcases c with c | c
  · refine ⟨k, Or.inr ⟨Or.inl c, ?_⟩⟩
    change z.2 + distY n t z.1 = -(v + distY n t u) + 2 * k
    rw [← e, c, distY_zero]
    simpa using b
  refine ⟨k + n, Or.inr ⟨Or.inr c, ?_⟩⟩
  change z.2 + distY n t z.1 = -(v + distY n t u) + 2 * ((k + n : ℤ) : ℝ)
  rw [← e, c, distY_one]
  push_cast
  change z.2 = -v + 2 * k at b
  linarith

theorem motion_continuous (n : ℤ) : Continuous (fun z : I × Boundary => motion n z.1 z.2) := by
  apply face_quotient.continuous_lift_prod_right
  have w (t u : I) (v : ℝ) :
      motion n t (proj ((u : ℝ), v)) = proj ((u : ℝ), v + distY n t u) :=
    motion_proj n t u.prop v
  have k (i : Bool) : Continuous (fun z : I × I × I =>
      motion n z.1 (face (i, z.2.1, z.2.2))) := by
    cases i
    · simp only [face, Bool.false_eq_true, ite_false, front, w]
      apply projection.continuous.comp
      unfold distY
      fun_prop
    simp only [face, ite_true, back_eq, w]
    apply projection.continuous.comp
    unfold distY
    fun_prop
  have g : Continuous (fun z : Bool × I × I × I =>
      motion n z.2.1 (face (z.1, z.2.2.1, z.2.2.2))) := continuous_prod_of_discrete_left.mpr k
  exact g.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))

theorem motion_inverse (n : ℤ) (t : I) (p : Boundary) :
    motion (-n) t (motion n t p) = p := by
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Strip.onto periods p
  change Strip.interval u at h
  rw [motion_proj n t h, motion_proj (-n) t h]
  simp [distY]

def right (n : ℤ) : Isotopy Boundary where
  atTime t := {
    toFun := motion n t
    invFun := motion (-n) t
    left_inv := motion_inverse n t
    right_inv := by
      intro p
      simpa only [neg_neg] using motion_inverse (-n) t p
    continuous_toFun := (motion_continuous n).comp (continuous_const.prodMk continuous_id)
    continuous_invFun := (motion_continuous (-n)).comp (continuous_const.prodMk continuous_id) }
  forward := motion_continuous n
  backward := motion_continuous (-n)

theorem right_start (n : ℤ) :
    ⇑((right n).atTime 0) = onSphere ⟨M.twist n, ⟨0, 0⟩⟩ := by
  funext p
  obtain ⟨⟨u, v⟩, h, rfl⟩ := Strip.onto periods p
  change Strip.interval u at h
  change motion n 0 (proj (u, v)) = proj (affine _ _)
  rw [motion_proj n 0 h]
  simp [affine, shift, linear, M.twist, distY, add_comm]

theorem right_marks (n : ℤ) (p : Boundary) (h : Path.Corner p) (t : I) :
    (right n).atTime t p = (right n).atTime 0 p := by
  obtain ⟨⟨i, b⟩, rfl⟩ := (marked_iff _).mp h
  change motion n t (proj ((bit i : ℝ), (bit b : ℝ))) = motion n 0 (proj ((bit i : ℝ), (bit b : ℝ)))
  rw [motion_proj n t (bit i).prop, motion_proj n 0 (bit i).prop]
  cases i <;> simp [bit, distY_one, distY_zero]

theorem right_fixed (n : ℤ) (d : Diamond) :
    (right n).atTime 1 (disk false d) = disk false d := by
  obtain ⟨z, rfl⟩ := polygon_onto d
  rw [disk_polygon]
  let r := (sector z).r
  have a : Strip.interval r := (valid z).1
  have h : Strip.interval (r / 2) := ⟨by linarith [a.1], by linarith [a.2]⟩
  change motion n 1 (proj (r / 2, angle (sector z))) = proj (r / 2, angle (sector z))
  rw [motion_proj n 1 h]
  have e : max 0 (4 * (r / 2) - 2) = 0 := max_eq_left (by linarith [a.2])
  norm_num [distY, e]

theorem right_proj {r : ℝ} (a : Strip.interval r) (v : ℝ) :
    (right 1).atTime 1 (proj (position true r, v)) =
      proj (position true r, v + Strip.rho (column r)) := by
  have h : Strip.interval (position true r) := by
    change Strip.interval (1 - r / 2)
    constructor <;> linarith [a.1, a.2]
  change motion 1 1 (proj (position true r, v)) = _
  rw [motion_proj _ _ h]
  have e : distY 1 1 (position true r) = Strip.rho (column r) := by
    have z : ((1 : I) : ℝ) = 1 := rfl
    simp only [distY, z, position, ite_true, Int.cast_one, Strip.rho, column, max_def, min_def]
    unfold Strip.interval at a
    grind
  rw [e]

end Jones.Arborescent.Pillow.Geometry.SumBall
