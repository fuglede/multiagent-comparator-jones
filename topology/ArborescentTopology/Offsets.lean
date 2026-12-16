import ArborescentTopology.Linear

/-!
# Isotopies for every integral offset

Conjugating a shear by translation and cancelling its linear part
leaves a vertical translation. A quarter turn gives the other axis.
This keeps the entire affine map when a marking crosses a cut.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

theorem affine_continuous (g : M.Marking) : Continuous (onSphere (R := ℝ) g) := by
  apply projection.isQuotientMap.continuous_iff.mpr
  have a : Continuous (affine (R := ℝ) g) := by unfold affine shift linear; fun_prop
  exact projection.continuous.comp a

theorem affine_comp (g h : M.Marking) :
    onSphere (R := ℝ) (compose g h) = onSphere g ∘ onSphere h := by
  funext p
  obtain ⟨z, rfl⟩ := projection.surjective p
  exact congrArg proj (compose_act g h z)

private theorem add_cancel (n : ℤ) (p : Boundary) :
    Path.flip ⟨-n, 0⟩ (Path.flip ⟨n, 0⟩ p) = p := by
  obtain ⟨z, rfl⟩ := projection.surjective p
  change proj (affine ⟨M.one, ⟨-n, 0⟩⟩ (affine ⟨M.one, ⟨n, 0⟩⟩ z)) = proj z
  simp [affine, shift, linear, M.one]

private def offsetX (n : ℤ) : Boundary ≃ₜ Boundary where
  toFun := Path.flip ⟨-n, 0⟩
  invFun := Path.flip ⟨n, 0⟩
  left_inv p := by simpa only [neg_neg] using add_cancel (-n) p
  right_inv := add_cancel n
  continuous_toFun := affine_continuous _
  continuous_invFun := affine_continuous _

theorem translate_y (n : ℤ) : StartsAtId (Path.flip ⟨0, n⟩) := by
  have a := (shear_path.conjugate (offsetX n)).comp (linear_path (M.twist (-1)) (by decide))
  convert a using 1
  funext p
  obtain ⟨z, rfl⟩ := projection.surjective p
  change proj (affine ⟨M.one, ⟨0, n⟩⟩ z) = proj (affine ⟨M.one, ⟨-n, 0⟩⟩
    (affine ⟨M.twist 1, ⟨0, 0⟩⟩ (affine ⟨M.one, ⟨n, 0⟩⟩ (affine ⟨M.twist (-1), ⟨0, 0⟩⟩ z))))
  apply congrArg proj
  simp [affine, shift, linear, M.one, M.twist]
  ring

theorem translate_x (n : ℤ) : StartsAtId (Path.flip ⟨n, 0⟩) := by
  have a := quarter_path.comp ((translate_y n).comp (linear_path M.turn.inv (by decide)))
  convert a using 1
  funext p
  obtain ⟨z, rfl⟩ := projection.surjective p
  change proj (affine ⟨M.one, ⟨n, 0⟩⟩ z) = proj (affine ⟨M.turn, ⟨0, 0⟩⟩
    (affine ⟨M.one, ⟨0, n⟩⟩ (affine ⟨M.turn.inv, ⟨0, 0⟩⟩ z)))
  simp [affine, shift, linear, M.one, M.turn, M.inv]

theorem marking_path (g : M.Marking) (h : g.linearPart.det = 1) :
    StartsAtId (onSphere g) := by
  have a := (translate_x g.offset.q).comp ((translate_y g.offset.p).comp (linear_path _ h))
  convert a using 1
  funext p
  obtain ⟨z, rfl⟩ := projection.surjective p
  change proj (affine g z) = proj (affine ⟨M.one, ⟨g.offset.q, 0⟩⟩
    (affine ⟨M.one, ⟨0, g.offset.p⟩⟩ (affine ⟨g.linearPart, ⟨0, 0⟩⟩ z)))
  simp [affine, shift, linear, M.one]

def undoMark (g : M.Marking) : M.Marking :=
  ⟨g.linearPart.inv, (g.linearPart.inv.act g.offset).sign (-1)⟩

theorem undo_det {g : M.Marking} (h : g.linearPart.det = 1) : (undoMark g).linearPart.det = 1 := by
  simp only [undoMark, M.det, M.inv] at *
  grind

theorem undo_compose {g : M.Marking} (h : g.linearPart.det = 1) :
    compose (undoMark g) g = ⟨M.one, ⟨0, 0⟩⟩ := by
  unfold M.det at h
  simp only [compose, undoMark, M.Marking.mk.injEq, M.mul, M.inv, M.one, M.mk.injEq,
    M.plus, M.act, V.sign, V.mk.injEq]
  grind

theorem undone {g : M.Marking} (h : g.linearPart.det = 1) :
    onSphere (R := ℝ) (undoMark g) ∘ onSphere g = id := by
  rw [← affine_comp, undo_compose h]
  exact lin_one

end Jones.Arborescent.Pillow.Geometry
