import ArborescentTopology.Neutral

/-!
# Pasting two changes of coordinates along the middle disk
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

open Ball

attribute [local irreducible] Ball.pt slice embed

def put (f : Bool → Ball ≃ₜ Ball) (z : Bool × Ball) :=
  embed z.1 (f z.1 z.2)

theorem put_quotient (f : Bool → Ball ≃ₜ Ball) : IsQuotientMap (put f) := by
  refine .of_surjective_continuous ?_ (continuous_prod_of_discrete_left.mpr
    (fun i => (embed_embedding i).continuous.comp (f i).continuous))
  intro x
  obtain ⟨i, y, rfl⟩ := embed_onto x
  obtain ⟨z, rfl⟩ := (f i).surjective y
  exact ⟨(i, z), rfl⟩

def Fits (f g : Ball ≃ₜ Ball) : Prop :=
  ∀ d, ∃ e, f (pt 1 (disk true d)) = pt 1 (disk true e) ∧
    g (pt 1 (disk false d)) = pt 1 (disk false e)

theorem Fits.move {f g : Ball ≃ₜ Ball} (h : Fits f g) {x y : Ball}
    (m : embed false x = embed true y) : embed false (f x) = embed true (g y) := by
  obtain ⟨d, rfl, rfl⟩ := (embed_meet x y).mp m
  exact (embed_meet ..).mpr (h d)

theorem fit_paste (f g : Ball ≃ₜ Ball) (h : Fits f g) (k : Fits f.symm g.symm) :
    ∃ H : Ball ≃ₜ Ball, (∀ x, H (embed false x) = embed false (f x)) ∧
      ∀ y, H (embed true y) = embed true (g y) := by
  let F (i : Bool) := if i then g else f
  have p (x y : Ball) : embed false x = embed true y ↔ embed false (f x) = embed true (g y) :=
    ⟨h.move, fun e => by simpa only [Homeomorph.symm_apply_apply] using k.move e⟩
  obtain ⟨H, e⟩ := common_quotient (put_quotient (fun _ => .refl _)) (put_quotient F)
    (by
      rintro ⟨i, x⟩ ⟨j, y⟩
      cases i <;> cases j
      · exact ((embed_embedding false).injective.eq_iff (a := x) (b := y)).trans
          (f.injective.eq_iff.symm.trans (embed_embedding false).injective.eq_iff.symm)
      · exact p x y
      · exact eq_comm.trans ((p y x).trans eq_comm)
      · exact ((embed_embedding true).injective.eq_iff (a := x) (b := y)).trans
          (g.injective.eq_iff.symm.trans (embed_embedding true).injective.eq_iff.symm))
  exact ⟨H, fun x => e (false, x), fun y => e (true, y)⟩

theorem relative_paste (f g : Ball ≃ₜ Ball) (h : Fits f g) (k : Fits f.symm g.symm)
    (l : ∀ d, f (pt 1 (disk false d)) = pt 1 (disk false d))
    (r : ∀ d, g (pt 1 (disk true d)) = pt 1 (disk true d)) (A B : Set Ball) :
    Relative (join A B) (join (f '' A) (g '' B)) := by
  obtain ⟨H, u, v⟩ := fit_paste f g h k
  apply Relative.of_fixed H
  · intro p
    obtain ⟨i, d, rfl⟩ := disk_onto p
    cases i
    · rw [← embed_outer false d, u, l]
    · rw [← embed_outer true d, v, r]
  · simp only [join, Set.image_union, Set.image_image, u, v]

/-- A sphere map supported in the right disk preserves that disk. -/
theorem keeps_right (F : Boundary ≃ₜ Boundary)
    (a : ∀ d, F (disk false d) = disk false d) (d : Diamond) :
    ∃ e, F (disk true d) = disk true e := by
  obtain ⟨i, e, k⟩ := disk_onto (F (disk true d))
  cases i
  · have m := F.injective ((a e).trans k)
    exact ⟨d, k.symm.trans m⟩
  exact ⟨e, k.symm⟩

end Jones.Arborescent.Pillow.Geometry.SumBall
