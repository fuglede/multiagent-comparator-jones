import ArborescentTopology.Straighten
import ArborescentTopology.Linear

/-!
# The reflected numerator pairing

On the second ball we use J(u,v) = (1-u,v). The induced direction is
the dual up to sign. This convention turns the symmetric integral
pairing q p' + p q' into the determinant of the attached directions.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Topology unitInterval

def reflection : M.Marking := ⟨⟨-1, 0, 0, 1⟩, ⟨1, 0⟩⟩

theorem reflection_proj (z : Plane) :
    onSphere reflection (proj z) = proj (Pillow.J z) := by
  change proj (affine reflection z) = _
  apply congrArg proj
  simp [reflection, affine, linear, shift, Pillow.J, sub_eq_add_neg, add_comm]

theorem reflection_twice (x : Boundary) :
    onSphere reflection (onSphere reflection x) = x := by
  obtain ⟨z, rfl⟩ := projection.surjective x
  rw [reflection_proj, reflection_proj]
  simp [Pillow.J]

theorem reflection_continuous : Continuous (onSphere (R := ℝ) reflection) := by
  apply projection.isQuotientMap.continuous_iff.mpr
  simp only [Function.comp_def, reflection_proj]
  exact projection.continuous.comp (show Continuous (Pillow.J (R := ℝ)) by unfold Pillow.J; fun_prop)

def reflect : Boundary ≃ₜ Boundary where
  toFun := onSphere reflection
  invFun := onSphere reflection
  left_inv := reflection_twice
  right_inv := reflection_twice
  continuous_toFun := reflection_continuous
  continuous_invFun := reflection_continuous

theorem reflected_lines (d : V) : reflect '' lines d = lines d.dual := by
  have v : V.Projective (reflection.linearPart.act d) d.dual := by
    right
    simp [reflection, M.act, V.dual, V.sign]
  rw [← lines_sign v]
  ext p
  constructor
  · rintro ⟨_, ⟨k, t, rfl⟩, rfl⟩
    exact ⟨_, _, (affine_line reflection d k t).symm⟩
  · rintro ⟨k, t, rfl⟩
    have e : reflection.move (reflection.move k) = k := by
      apply V.eq <;> simp [reflection, M.Marking.move, M.plus, M.act]
    exact ⟨_, ⟨reflection.move k, t, rfl⟩, by
      change onSphere reflection (along d (reflection.move k) t) = _
      rw [affine_line, e]⟩

namespace Ball

/-- Extend an angular homeomorphism radially over the entire ball. -/
def coneMap (f : Boundary ≃ₜ Boundary) : Ball ≃ₜ Ball :=
  (extend (.constant f) (fun _ _ => 0) continuous_const).atTime 0

attribute [local irreducible] pt act

theorem coneMap_pt (f : Boundary ≃ₜ Boundary) (r : I) (p : Boundary) :
    coneMap f (pt r p) = pt r (f p) := act_pt (fun _ => f) r p

theorem coneMap_push (f : Boundary ≃ₜ Boundary) (A P : Set Boundary) :
    coneMap f '' push A P = push (f '' A) (f '' P) := by
  ext x
  constructor
  · rintro ⟨_, (⟨p, hp, rfl⟩ | ⟨r, hr, p, hp, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨p, hp, rfl⟩, (coneMap_pt _ _ _).symm⟩
    · exact Or.inr ⟨r, hr, _, ⟨p, hp, rfl⟩, (coneMap_pt _ _ _).symm⟩
  · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩)
    · exact ⟨_, Or.inl ⟨p, hp, rfl⟩, coneMap_pt _ _ _⟩
    · exact ⟨_, Or.inr ⟨r, hr, p, hp, rfl⟩, coneMap_pt _ _ _⟩

theorem reflected_slope (d : V) : coneMap reflect '' slope d = slope d.dual := by
  have a : reflect '' corners = corners := by
    change reflect '' {p : Boundary | Path.Corner p} = {p | Path.Corner p}
    rw [← corners_lines, reflected_lines]
    rfl
  rw [slope, coneMap_push, reflected_lines, a]
  rfl

theorem Relative.coneMap_image {A B : Set Ball} (h : Relative A B) (g : Boundary ≃ₜ Boundary) :
    Relative (coneMap g '' A) (coneMap g '' B) := by
  obtain ⟨H, e, k, rfl⟩ := h
  let f := coneMap g
  refine ⟨(.compose (.constant f) (H.compose (.constant f.symm))), ?_, ?_, ?_⟩
  · intro x
    change f (H.atTime 0 (f.symm x)) = x
    rw [e, Homeomorph.apply_symm_apply]
  · intro t p
    obtain ⟨q, rfl⟩ := g.surjective p
    change f (H.atTime t (f.symm (pt 1 (g q)))) = _
    rw [← show f (pt 1 q) = _ from coneMap_pt g 1 q, Homeomorph.symm_apply_apply, k]
  · change (fun x => f (H.atTime 1 (f.symm x))) '' f '' A = f '' H.atTime 1 '' A
    rw [Set.image_image, Set.image_image]
    simp

end Ball

namespace Three

def numerator (A B : Set Ball) : Set Model := link A (Ball.coneMap reflect '' B)

theorem numerator_relative {A B C D : Set Ball} (a : Ball.Relative A C) (b : Ball.Relative B D) :
    Ambient (numerator A B) (numerator C D) := link_relative a (b.coneMap_image reflect)

theorem link_linear (a b : V) (g : M) (h : g.det = 1) :
    Ambient (link (Ball.slope a) (Ball.slope b))
      (link (Ball.slope (g.act a)) (Ball.slope (g.act b))) := by
  obtain ⟨H, e, k⟩ := linear_path g h
  let K := Ball.extend H (fun t _ => t) continuous_fst
  have m (t r p) : K.atTime t (Ball.pt r p) = Ball.pt r (H.atTime t p) :=
    Ball.act_pt (fun _ => H.atTime t) r p
  have start (x) : K.atTime 0 x = x := by
    obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
    rw [m, e]
  have z (v) : K.atTime 1 '' Ball.slope v = Ball.slope (g.act v) := by
    have d : K.atTime 1 = Ball.coneMap (H.atTime 1) := by
      ext x : 1
      obtain ⟨⟨r, p⟩, rfl⟩ := Ball.pt_onto x
      rw [m, Ball.coneMap_pt]
    have w : ⇑(H.atTime 1) = onSphere ⟨g, ⟨0, 0⟩⟩ := funext k
    rw [d, Ball.slope, Ball.coneMap_push, w, affine_lines _ h, Ball.corners, affine_corners _ h]
    rfl
  rw [← z a, ← z b]
  exact link_motion (fun _ => K) H.atTime (fun _ => start) (fun t _ => m t 1) _ _

end Three
end Jones.Arborescent.Pillow.Geometry
