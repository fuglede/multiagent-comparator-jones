import ArborescentTopology.SupportedJoin

/-!
# Choosing representatives of markings supported away from a fixed corner
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

attribute [local irreducible] Ball.pt wedge slice embed

def Protect (g : M) := g.det = 1 ∧ ∃ k : V, ∀ {A J : Set Ball}, Collared A → Upper J →
  Relative (action g k (join A J)) (join (action g k A) J)

theorem marked_motion (H : Isotopy Boundary)
    (m : ∀ p : Boundary, Path.Corner p → ∀ t, H.atTime t p = H.atTime 0 p)
    {A} (a : Collared A) :
    Relative (applyMap (H.atTime 0) A) (coneMap (H.atTime 1) '' A) := by
  obtain ⟨f, u, v⟩ := a.extend H m
  rw [← u]
  apply Relative.of_fixed (f.symm.trans (coneMap (H.atTime 1)))
  · intro p
    obtain ⟨q,rfl⟩ := (H.atTime 1).surjective p
    change coneMap _ (f.symm _) = _
    rw [← v, Homeomorph.symm_apply_apply, coneMap_pt, v]
  change (fun x => coneMap _ (f.symm x)) '' _ = _
  rw [Set.image_image]
  simp only [Homeomorph.symm_apply_apply]

theorem protect_of_motion (g : M) (d : g.det = 1) (k : V) (H : Isotopy Boundary)
    (start : ⇑(H.atTime 0) = onSphere ⟨g, k⟩)
    (m : ∀ p : Boundary, Path.Corner p → ∀ t, H.atTime t p = H.atTime 0 p)
    (fix : ∀ x, NE x → coneMap (H.atTime 1) x = x) : Protect g := by
  refine ⟨d,k,?_⟩
  intro A J a j
  have b : H.atTime 1 '' corners = corners := by
    have e : H.atTime 1 '' corners = H.atTime 0 '' corners :=
      Set.image_congr (fun p h => m p h 1)
    rw [e, start]
    exact affine_corners _ d
  rw [action, action, ← start]
  refine (marked_motion H m (a.sum j.1)).trans
    ((commute a j _ (a.cone _ b) ?_ fix).trans
      (join_relative (marked_motion H m a).symm (.refl J)))
  intro p
  obtain ⟨q, rfl⟩ := (H.atTime 1).surjective p
  exact ⟨q, (coneMap _).eq_symm_apply.mpr (coneMap_pt ..)⟩

theorem protect_left (n : ℤ) : Protect (M.twist n) := by
  apply protect_of_motion _ (Redraw.twist_det n) _ (left n) (left_start n) (left_marks n)
  intro x h
  obtain ⟨r,d,rfl⟩ := right_disk h.1
  rw [coneMap_pt, left_fixed]

def sideways (n : ℤ) := M.turn.inv.mul ((M.twist n).mul M.turn)

theorem protect_bottom (n : ℤ) : Protect (sideways n) := by
  let g : M.Marking := ⟨M.turn, ⟨0, 1⟩⟩
  let u : M.Marking := ⟨M.twist n, ⟨0, -n⟩⟩
  obtain ⟨K, _, t⟩ := marking_path g (by decide)
  let Q := K.atTime 1
  have a : ⇑Q = onSphere g := funext t
  have b : ⇑Q.symm = onSphere (undoMark g) := by
    funext p
    obtain ⟨q, rfl⟩ := Q.surjective p
    rw [Homeomorph.symm_apply_apply, a]
    exact congrFun (undone (g := g) (by decide)) q |>.symm
  let H := (Isotopy.constant Q.symm).compose ((left n).compose (Isotopy.constant Q))
  have e : ⇑(H.atTime 0) = onSphere (compose (undoMark g) (compose u g)) := by
    rw [affine_comp, affine_comp, ← a, ← b, show onSphere (R := ℝ) u = _ from (left_start n).symm]
    rfl
  have m (p : Boundary) (h : Path.Corner p) (t : I) : H.atTime t p = H.atTime 0 p := by
    have k : Q p ∈ corners := by
      rw [a]
      have q : onSphere g p ∈ onSphere g '' {r : Boundary | Path.Corner r} := ⟨_, h, rfl⟩
      rw [affine_corners g (by decide)] at q
      exact q
    exact congrArg Q.symm (left_marks n _ k t)
  have f (x) (h : NE x) : coneMap (H.atTime 1) x = x := by
    have y : coneMap Q x = lift M.turn ⟨0,1⟩ x := by
      obtain ⟨⟨r,p⟩,rfl⟩ := pt_onto x
      rw [coneMap_pt, lift_pt, a]
    have l : 0 < (xy (coneMap Q x)).1 := by rw [y, (turn_view x).1]; exact h.2
    obtain ⟨r, d, z⟩ := right_disk l
    have w : x = pt r (Q.symm (disk true d)) := by
      apply (coneMap Q).injective
      rw [coneMap_pt, Homeomorph.apply_symm_apply, z]
    rw [w, coneMap_pt]
    change pt r (Q.symm ((left n).atTime 1 (Q (Q.symm _)))) = _
    rw [Homeomorph.apply_symm_apply, left_fixed]
  exact protect_of_motion _ (by simp [sideways, M.det_mul, Redraw.twist_det]; rfl)
    (compose (undoMark g) (compose u g)).offset H e m f

theorem Protect.mul {g h : M} (a : Protect g) (b : Protect h) : Protect (g.mul h) := by
  obtain ⟨d,k,q⟩ := a
  obtain ⟨v,l,r⟩ := b
  refine ⟨by rw [M.det_mul,d,v,mul_one], M.plus (g.act l) k, ?_⟩
  intro A J c j
  have t := (action_relative (r c j) g k d).trans (q (c.marking _ _ v) j)
  rwa [action_comp, action_comp] at t

theorem protect_turn : Protect M.turn := by
  have p := protect_left (-1)
  exact p.mul ((protect_bottom (-1)).mul p)

theorem protect_word (w : M.Word) : Protect w.val ∧ Protect w.val.inv := by
  induction w with
  | empty => exact ⟨protect_left 0, protect_left 0⟩
  | S => exact ⟨protect_turn, protect_turn.mul (protect_turn.mul protect_turn)⟩
  | T => exact ⟨protect_left 1, protect_left (-1)⟩
  | rev w ih =>
    rw [M.Word.val, show w.val.inv.inv = w.val by simp [M.inv]]
    exact ih.symm
  | cat u v a b =>
    rw [M.Word.val, Redraw.inv_mul]
    exact ⟨a.1.mul b.1, b.2.mul a.2⟩

theorem protected_marking (g : M) (d : g.det = 1) : Protect g := by
  let k := g.a.natAbs + g.b.natAbs + g.c.natAbs + g.d.natAbs
  obtain ⟨w, e, _⟩ := M.short k g d (by unfold k M.Small; omega)
  rw [← e]
  exact (protect_word w).1

end Jones.Arborescent.Pillow.Geometry.Insertion
