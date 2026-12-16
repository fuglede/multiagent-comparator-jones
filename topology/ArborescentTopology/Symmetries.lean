import ArborescentTopology.Octants

/-!
# Quarter turns and the integral offsets in the projected disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

attribute [local irreducible] Ball.pt act

def lift (g : M) (k : V) := act (fun _ => onSphere ⟨g, k⟩)

theorem lift_homeo {g : M} (h : g.det = 1) (k : V) :
    ∃ F : Ball ≃ₜ Ball, ⇑F = lift g k := by
  obtain ⟨H, _, e⟩ := marking_path ⟨g, k⟩ h
  have q : ⇑(H.atTime 1) = onSphere ⟨g, k⟩ := funext e
  rw [lift, ← q]
  exact ⟨coneMap (H.atTime 1), rfl⟩

theorem lift_pt (g : M) (k : V) (s : I) (p : Boundary) :
    lift g k (pt s p) = pt s (onSphere ⟨g, k⟩ p) := act_pt _ _ _

def turn : Plane ≃ₜ Plane where
  toFun p := (p.2, -p.1)
  invFun p := (-p.2, p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem turn_view (x : Ball) :
    xy (lift M.turn ⟨0, 1⟩ x) = turn (xy x) ∧ alt (lift M.turn ⟨0, 1⟩ x) = alt x := by
  obtain ⟨s, i, b, j, a, c, rfl⟩ := sectors x
  have h : onSphere ⟨M.turn, ⟨0, 1⟩⟩ (vertex i b j a c) = vertex b (!i) j c a := by
    rw [vertex_face, vertex_face, axis_flip]
    cases j
    · exact (Pillow.quarter _ _).1
    · exact (Pillow.quarter _ _).2
  rw [lift_pt, h, (sector_view ..).1, (sector_view ..).2,
    (sector_view ..).1, (sector_view ..).2, max_comm (c:ℝ) (a:ℝ)]
  have t : sign (!i) = -sign i := by cases i <;> simp [sign]
  exact ⟨Prod.ext rfl (by change _ = -(_ * sign i * _); rw [t]; ring), rfl⟩

def reflectAxis (b : Bool) (x : ℝ) : ℝ := if b then -x else x

def flipPlane (u v : Bool) : Plane ≃ₜ Plane where
  toFun p := (reflectAxis u p.1, reflectAxis v p.2)
  invFun p := (reflectAxis u p.1, reflectAxis v p.2)
  left_inv p := by cases u <;> cases v <;> simp [reflectAxis]
  right_inv p := by cases u <;> cases v <;> simp [reflectAxis]
  continuous_toFun := by unfold reflectAxis; split_ifs <;> fun_prop
  continuous_invFun := by unfold reflectAxis; split_ifs <;> fun_prop

def shiftBy (u v : Bool) : V := ⟨if u then 1 else 0, if v then 1 else 0⟩

theorem reduce_offset (k : V) : ∃ u v, lift M.one k = lift M.one (shiftBy u v) := by
  obtain ⟨u, a⟩ := bit_mod k.q
  obtain ⟨v, c⟩ := bit_mod k.p
  refine ⟨u, v, ?_⟩
  have h : onSphere (R := ℝ) ⟨M.one, k⟩ = onSphere ⟨M.one, shiftBy u v⟩ := by
    funext p
    obtain ⟨z, rfl⟩ := projection.surjective p
    change proj (affine _ z) = proj (affine _ z)
    refine proj_eq.mpr ⟨⟨k.q/2, k.p/2⟩, Or.inl ?_⟩
    simp only [affine, shift, period, Prod.mk.injEq, shiftBy]
    cases u <;> cases v <;> simp [bit] at a c ⊢ <;> constructor <;> linarith
  rw [lift, lift, h]

open Diagram (toggle)

private theorem flip_vertex (u v i b j : Bool) (a c : I) :
    onSphere ⟨M.one, shiftBy u v⟩ (vertex i b j a c) =
    vertex (toggle u i) (toggle v b) (toggle u (toggle v j)) a c := by
  rw [vertex_face, vertex_face]
  have h := Pillow.flips (axis i a) (axis b c)
  cases u <;> cases v <;> cases j <;> simp only [toggle, Bool.false_eq_true, ite_false, ite_true,
    Bool.not_false, Bool.not_true, axis_flip]
  · change lin M.one _ = _
    rw [lin_one]; rfl
  · change lin M.one _ = _
    rw [lin_one]; rfl
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.1
  · exact h.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2

theorem flip_view (u v : Bool) (x : Ball) :
    xy (lift M.one (shiftBy u v) x) = flipPlane u v (xy x) ∧
    alt (lift M.one (shiftBy u v) x) = reflectAxis u (reflectAxis v (alt x)) := by
  obtain ⟨s, i, b, j, a, c, rfl⟩ := sectors x
  rw [lift_pt, flip_vertex, (sector_view ..).1, (sector_view ..).2,
    (sector_view ..).1, (sector_view ..).2]
  have h (u i : Bool) (p q : ℝ) :
      p * sign (toggle u i) * q = reflectAxis u (p * sign i * q) := by
    cases u <;> cases i <;> simp [toggle, reflectAxis, sign]
  exact ⟨Prod.ext (h ..) (h ..), by rw [h, h]⟩

end Jones.Arborescent.Pillow.Geometry.Screen
