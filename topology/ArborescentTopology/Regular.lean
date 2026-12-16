import ArborescentTopology.DoublePoints

/-!
# Projection counts under isotopy of the inputs and assembly in the ball
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

structure Regular (A : Set Ball) (n : ℕ) : Prop where
  thin : ∀ x ∈ A, Thin x
  count : (doubles xy A).encard = n
  binary : Binary xy A
  transverse : ∀ p ∈ doubles xy A, Transverse xy A p

namespace Regular

variable {A B : Set Ball} {n m : ℕ}

theorem image (r : Regular A n) (f : Ball → Ball) (g : Plane ≃ₜ Plane)
    (c : Continuous f) (i : Function.Injective f)
    (h : ∀ x, Thin x → xy (f x) = g (xy x) ∧ Thin (f x)) :
    Regular (f '' A) n := by
  have e (x) (a : x ∈ A) := (h x (r.thin x a)).1
  have eq := doubles_image i (Set.injOn_of_injective g.injective) e
  constructor
  · rintro _ ⟨x, a, rfl⟩
    exact (h x (r.thin x a)).2
  · rw [eq, g.injective.encard_image, r.count]
  · exact r.binary.image (Set.injOn_of_injective g.injective) e
  · rw [eq]
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨H, u, rfl, d, b, j⟩ := r.transverse p hp
    refine ⟨H.trans g, fun s => f ∘ u s, rfl, i.ne d, fun s => c.comp (b s), ?_⟩
    intro s t
    exact ⟨⟨_, (j s t).1, rfl⟩, (e _ (j s t).1).trans (congrArg g (j s t).2)⟩

theorem union (a : Regular A n) (b : Regular B m) (h : Clean xy A B) :
    Regular (A ∪ B) (n+m) := by
  constructor
  · rintro x (k|k)
    · exact a.thin x k
    · exact b.thin x k
  · rw [h.doubles_union, Set.encard_union_eq h.disjoint, a.count, b.count, Nat.cast_add]
  · exact h.binary a.binary b.binary
  · rw [h.doubles_union]
    rintro p (k|k)
    · exact (a.transverse _ k).mono Set.subset_union_left
    · exact (b.transverse _ k).mono Set.subset_union_right

theorem sum (a : Regular A n) (b : Regular B m) :
    Regular (put false '' A ∪ put true '' B) (n+m) := by
  have k (i : Bool) {C : Set Ball} {l : ℕ} (u : Regular C l) : Regular (put i '' C) l :=
    u.image _ (halfMap i) (put_continuous i) (put_injective i) fun _ t =>
      ⟨(put_view i t).1, put_thin i t⟩
  apply (k false a).union (k true b)
  rintro _ ⟨x,h,rfl⟩ _ ⟨y,r,rfl⟩ e
  exact (seam (a.thin x h) (b.thin y r) e).1

theorem rotate (a : Regular A n) : Regular (action M.turn ⟨0,1⟩ A) n := by
  obtain ⟨F, eq⟩ := lift_homeo (g := M.turn) (by decide) ⟨0,1⟩
  apply a.image (lift M.turn ⟨0,1⟩) turn (eq ▸ F.continuous) (eq ▸ F.injective)
  intro x t
  refine ⟨(turn_view _).1, ?_⟩
  rw [Thin, (turn_view _).1, (turn_view _).2]
  change 3 * |alt x| ≤ 2 * (1 - |(xy x).2| - |-(xy x).1|)
  rw [abs_neg]
  unfold Thin gap at t
  linarith

theorem translate (a : Regular A n) (k : V) : Regular (action M.one k A) n := by
  obtain ⟨F, eq⟩ := lift_homeo (g := M.one) (by decide) k
  obtain ⟨u, v, r⟩ := reduce_offset k
  apply a.image (lift M.one k) (flipPlane u v) (eq ▸ F.continuous) (eq ▸ F.injective)
  intro x t
  rw [r]
  refine ⟨(flip_view ..).1, ?_⟩
  rw [Thin, (flip_view ..).1, (flip_view ..).2]
  have e (b : Bool) (x : ℝ) : |reflectAxis b x| = |x| := by cases b <;> simp [reflectAxis]
  change _ ≤ 2 * (1 - |reflectAxis u (xy x).1| - |reflectAxis v (xy x).2|)
  rw [e, e, e, e]
  exact t

theorem reflect_input (a : Regular A n) : Regular (coneMap reflect '' A) n := by
  apply a.image _ (flipPlane true false) (coneMap reflect).continuous (coneMap reflect).injective
  intro x t
  refine ⟨(mirror_view x).1, ?_⟩
  rw [Thin, (mirror_view x).1, (mirror_view x).2]
  simpa only [gap, abs_neg] using (show 3 * |alt x| ≤ 2 * gap (xy x) from t)

end Regular

end Jones.Arborescent.Pillow.Geometry.Screen
