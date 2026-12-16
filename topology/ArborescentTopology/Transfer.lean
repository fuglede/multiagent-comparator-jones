import ArborescentTopology.Pairing
import ArborescentTopology.Offsets

/-!
# Moving a boundary operation through the closing sphere

The target map on the other side is J g⁻¹ J. We keep its translation:
a right shear becomes a left shear. The theorem applies to arbitrary
subsets of the two balls, including nonrational tangles.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open unitInterval

namespace Ball

def applyMap (f : Boundary → Boundary) (S : Set Ball) : Set Ball :=
  act (fun _ => f) '' S

attribute [local irreducible] pt act

theorem applyMap_homeo (g : Boundary ≃ₜ Boundary) (S : Set Ball) :
    applyMap g S = coneMap g '' S := rfl

theorem applyMap_id (S : Set Ball) : applyMap id S = S := by
  have e : act (fun _ => id) = id := by
    funext x
    obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
    rw [act_pt]; rfl
  rw [applyMap, e, Set.image_id]

theorem applyMap_comp (f g : Boundary → Boundary) (S : Set Ball) :
    applyMap f (applyMap g S) = applyMap (f ∘ g) S := by
  have e : (fun x => act (fun _ => f) (act (fun _ => g) x)) = act (fun _ => f ∘ g) := by
    funext x
    obtain ⟨⟨r, p⟩, rfl⟩ := pt_onto x
    rw [act_pt, act_pt, act_pt]
    rfl
  rw [applyMap, applyMap, Set.image_image, e]
  rfl

theorem applyMap_affine (g : M.Marking) (h : g.linearPart.det = 1) (v : V) :
    applyMap (onSphere g) (slope v) = slope (g.linearPart.act v) := by
  obtain ⟨H, _, e⟩ := marking_path g h
  have eq : ⇑(H.atTime 1) = onSphere g := funext e
  rw [← eq, applyMap_homeo, slope, coneMap_push, eq, affine_lines _ h, corners, affine_corners _ h]
  rfl

end Ball

namespace Three

open Ball

theorem link_action {f : Boundary → Boundary} (h : StartsAtId f) (A B : Set Ball) :
    Ambient (link A B) (link (applyMap f A) (applyMap f B)) := by
  obtain ⟨H, e, k⟩ := h
  let K := Ball.extend H (fun t _ => t) continuous_fst
  have m (t r p) : K.atTime t (Ball.pt r p) = Ball.pt r (H.atTime t p) :=
    Ball.act_pt (fun _ => H.atTime t) r p
  have z (x) : K.atTime 0 x = x := by
    obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
    rw [m, e]
  rw [← show ⇑(H.atTime 1) = f from funext k]
  exact link_motion (fun _ => K) H.atTime (fun _ => z) (fun t _ => m t 1) _ _

def opposite (g : M.Marking) := compose reflection (compose (undoMark g) reflection)

theorem opposite_part (g : M.Marking) : (opposite g).linearPart = g.linearPart.adj := by
  simp [opposite, compose, reflection, undoMark, M.inv, M.adj, M.mul]

theorem opposite_shear (n : ℤ) :
    opposite ⟨M.twist n, ⟨0, 0⟩⟩ = ⟨M.twist n, ⟨0, -n⟩⟩ := by
  simp [opposite, compose, reflection, undoMark, M.inv, M.twist, M.mul, M.plus, M.act, V.sign]

theorem opposite_turn : opposite ⟨M.turn, ⟨0, 1⟩⟩ = ⟨M.turn, ⟨0, 1⟩⟩ := by rfl

theorem reflect_opposite (g : M.Marking) :
    ⇑reflect ∘ onSphere (opposite g) = onSphere (undoMark g) ∘ reflect := by
  rw [opposite, affine_comp, affine_comp]
  funext p
  exact reflection_twice _

theorem transfer (A B : Set Ball) (g : M.Marking) (h : g.linearPart.det = 1) :
    Ambient (numerator (applyMap (onSphere g) A) B)
      (numerator A (applyMap (onSphere (opposite g)) B)) := by
  have m := link_action (marking_path (undoMark g) (undo_det h))
    (applyMap (onSphere g) A) (applyMap reflect B)
  rw [applyMap_comp, undone h, applyMap_id, applyMap_comp, ← reflect_opposite,
    ← applyMap_comp] at m
  exact m

theorem transfer_shear (A B : Set Ball) (n : ℤ) :
    Ambient (numerator (applyMap (onSphere ⟨M.twist n, ⟨0, 0⟩⟩) A) B)
      (numerator A (applyMap (onSphere ⟨M.twist n, ⟨0, -n⟩⟩) B)) := by
  rw [← opposite_shear n]
  exact transfer A B _ (by simp [M.det, M.twist])

/-- The extra offset genuinely changes a marked value. -/
theorem transferred_origin :
    onSphere ⟨M.twist 1, ⟨0, 0⟩⟩ (mark (false, false)) = mark (false, false) ∧
    onSphere (opposite ⟨M.twist 1, ⟨0, 0⟩⟩) (mark (false, false)) = mark (false, true) ∧
    mark (false, false) ≠ mark (false, true) := by
  rw [opposite_shear]
  refine ⟨?_, ?_, fun h => by have := mark_injective h; contradiction⟩
  · change proj (affine ⟨M.twist 1, ⟨0, 0⟩⟩ (0, 0)) = proj (0, (0 : ℝ))
    simp [affine, shift, linear, M.twist]
  · change proj (affine ⟨M.twist 1, ⟨0, -1⟩⟩ (0, 0)) = proj (0, (1 : ℝ))
    exact proj_eq.mpr ⟨⟨0, -1⟩, Or.inl (by norm_num [period, affine, shift, linear, M.twist])⟩

end Three
end Jones.Arborescent.Pillow.Geometry
