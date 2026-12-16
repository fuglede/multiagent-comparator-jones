import ArborescentTopology.Ambient
import ArborescentTopology.Rational

/-!
# Unmarked ambient isotopies of determinant-one boundary maps

The terminal shear is a half twist. First undo the deformation from
the affine map, then express the linear quarter turn using three
shears. No mapping class group theorem is used. Marked points can
move during these unmarked isotopies of the whole sphere.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

def StartsAtId (f : Boundary → Boundary) :=
  ∃ H : Isotopy Boundary, (∀ p, H.atTime 0 p = p) ∧ ∀ p, H.atTime 1 p = f p

namespace StartsAtId

theorem comp {f g : Boundary → Boundary} (a : StartsAtId f) (b : StartsAtId g) :
    StartsAtId (f ∘ g) := by
  obtain ⟨H, e, h⟩ := a
  obtain ⟨K, d, k⟩ := b
  refine ⟨H.compose K, fun p => ?_, fun p => ?_⟩
  · change H.atTime 0 (K.atTime 0 p) = p
    rw [e, d]
  · change H.atTime 1 (K.atTime 1 p) = _
    rw [h, k]; rfl

theorem inverse {f g : Boundary → Boundary} (a : StartsAtId f) (e : ∀ p, f (g p) = p) :
    StartsAtId g := by
  obtain ⟨H, d, h⟩ := a
  exact ⟨H.inverse, fun p => (H.atTime 0).symm_apply_eq.mpr (d p).symm,
    fun p => (H.atTime 1).symm_apply_eq.mpr ((h (g p)).trans (e p)).symm⟩

theorem conjugate (e : Boundary ≃ₜ Boundary) {f : Boundary → Boundary}
    (a : StartsAtId f) : StartsAtId (e ∘ f ∘ e.symm) := by
  obtain ⟨H, d, h⟩ := a
  refine ⟨(Isotopy.constant e).compose (H.compose (.constant e.symm)), fun p => ?_, fun p => ?_⟩
  · change e (H.atTime 0 (e.symm p)) = _
    rw [d, Homeomorph.apply_symm_apply]
  · exact congrArg e (h (e.symm p))

end StartsAtId

def lin (g : M) : Boundary → Boundary := onSphere ⟨g, ⟨0, 0⟩⟩

theorem lin_one : lin M.one = id := by
  funext p
  induction p using Quot.inductionOn with
  | _ y =>
    change proj (affine _ y) = proj y
    simp [affine, shift, linear, M.one]

theorem lin_mul (a b : M) : lin (a.mul b) = lin a ∘ lin b := by
  funext p
  induction p using Quot.inductionOn with
  | _ y =>
    have e : compose ⟨a, ⟨0, 0⟩⟩ ⟨b, ⟨0, 0⟩⟩ = ⟨a.mul b, ⟨0, 0⟩⟩ := by
      simp [compose, M.plus, M.act]
    have k := compose_act ⟨a, ⟨0, 0⟩⟩ ⟨b, ⟨0, 0⟩⟩ y
    rw [e] at k
    exact congrArg proj k

theorem lin_cancel (a : M) (h : a.det = 1) (p : Boundary) :
    lin a (lin a.inv p) = p := by
  have e : a.mul a.inv = M.one := by
    unfold M.det at h
    apply M.eq <;> simp only [M.one, M.mul, M.inv] <;> grind
  change (lin a ∘ lin a.inv) p = p
  rw [← lin_mul, e, lin_one]
  rfl

theorem shear_path : StartsAtId (lin (M.twist 1)) := by
  let d : M.Drawing := ⟨.T, (false, false)⟩
  let H := drawing d
  let K := Patch.ambient
  have h (p) : H.atTime 0 p = lin (M.twist 1) p := starts_at (Ball.drawing_realizes d) p
  have k (p) : K.atTime 1 p = H.atTime 1 p :=
    (Patch.ambient_ends p).2.1.trans (congrFun (Ball.plain .T) p).symm
  refine ⟨(Isotopy.constant (H.atTime 0)).compose (H.inverse.compose K),
    fun p => ?_, fun p => ?_⟩
  · change H.atTime 0 ((H.atTime 0).symm (K.atTime 0 p)) = p
    rw [Homeomorph.apply_symm_apply]
    exact (Patch.ambient_ends p).1
  · change H.atTime 0 ((H.atTime 1).symm (K.atTime 1 p)) = _
    rw [k, Homeomorph.symm_apply_apply, h]

theorem quarter_path : StartsAtId (lin M.turn) := by
  obtain ⟨k, r⟩ := M.correct_marks ⟨M.turn, ⟨0, 0⟩⟩ Path.S Path.T .S rfl
  let Q := (drawing ⟨.S, k⟩).atTime 0
  have a : ⇑Q = lin M.turn := funext (starts_at r)
  have b : ⇑Q.symm = lin M.turn.inv := by
    funext p
    apply Q.symm_apply_eq.mpr
    rw [a, lin_cancel _ (by decide)]
  have j := StartsAtId.conjugate Q shear_path
  rw [a, b, ← lin_mul, ← lin_mul] at j
  have d := shear_path.comp (j.comp shear_path)
  rw [← lin_mul, ← lin_mul] at d
  have e : lin M.turn.inv = lin M.turn := by
    funext p
    induction p using Quot.inductionOn with
    | _ y =>
      change proj (affine _ y) = proj (affine _ y)
      exact proj_eq.mpr ⟨⟨0, 0⟩, Or.inr (by simp [affine, shift, linear, M.turn, M.inv, neg, period])⟩
  rw [← e]
  exact d

theorem word_path (w : M.Word) : StartsAtId (lin w.val) := by
  induction w with
  | empty =>
    rw [M.Word.val, lin_one]
    exact ⟨.constant (.refl _), fun _ => rfl, fun _ => rfl⟩
  | S => exact quarter_path
  | T => exact shear_path
  | rev w ih => exact ih.inverse (lin_cancel _ w.unimodular)
  | cat u v a b => rw [M.Word.val, lin_mul]; exact a.comp b

theorem linear_path (g : M) (h : g.det = 1) : StartsAtId (lin g) := by
  let k := g.a.natAbs + g.b.natAbs + g.c.natAbs + g.d.natAbs
  obtain ⟨w, e, _⟩ := M.short k g h (by unfold k M.Small; omega)
  rw [← e]
  exact word_path w

end Jones.Arborescent.Pillow.Geometry
