import ArborescentTopology.EndShear
import ArborescentTopology.Slice
import ArborescentTopology.Crossing

/-!
# Putting an actual half twist between the two attaching disks
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.SumBall

open Topology unitInterval Patch

theorem disk_rotate (d : Diamond) :
    disk true (rotate 1 d) = (right 1).atTime 1 (disk true d) := by
  obtain ⟨z, rfl⟩ := polygon_onto d
  obtain ⟨w, e⟩ := polygon_onto (rotate 1 (polygon z))
  have m := rotate_one (polygon z)
  rw [← e, chart_point (valid w) rfl, chart_point (valid z) rfl, pin, pin,
    shear_strip (column_bounds (valid z).1).1] at m
  rw [← e, disk_polygon, disk_polygon, endProj, endProj, right_proj (valid z).1]
  let r := (sector w).r
  let s := (sector z).r
  let u := angle (sector w)
  let v := angle (sector z) + Strip.rho (column s)
  have a : Strip.interval r := (valid w).1
  have b : Strip.interval s := (valid z).1
  have k {t : ℝ} (f : Strip.interval t) : Strip.interval (position true t) := by
    change Strip.interval (1 - t / 2)
    constructor <;> linarith [f.1, f.2]
  have h := (Strip.seams (x := (column r, u)) (y := (column s, v))
    (column_bounds a).1 (column_bounds b).1).mp (proj_eq.mp m)
  apply proj_eq.mpr
  apply (Strip.seams (x := (position true r, u)) (y := (position true s, v)) (k a) (k b)).mpr
  obtain ⟨g, j, l⟩ := h
  change column r = column s at g
  have t : r = s := by unfold column at g; linarith
  refine ⟨congrArg (position true) t, j, l.imp_right ?_⟩
  rintro ⟨h, p⟩
  refine ⟨Or.inr ?_, p⟩
  change 1 - r / 2 = 1
  change column r = 0 ∨ column r = 1 at h
  unfold column at h
  rcases h with h | h <;> linarith [a.2]

theorem rotate_rim (t : ℝ) {d : Diamond} (h : norm d.val = 1) : rotate t d = d := by
  obtain ⟨z, rfl⟩ := polygon_onto d
  have e : z.2.1 = 1 := Subtype.ext ((norm_one z).mp h)
  have a : half ≤ (1 : I) := half.prop.2
  rw [← ring_point z, e, ← polar_outer a, rotate_fixed]

theorem rotate_rim_iff (t : ℝ) (d : Diamond) :
    norm (rotate t d).val = 1 ↔ norm d.val = 1 := by
  constructor
  · intro a
    have e := rotate_rim (-t) a
    rw [rotate_add, neg_add_cancel, rotate_zero] at e
    rwa [e]
  intro a
  rwa [rotate_rim _ a]

attribute [local irreducible] Ball.pt slice rotate

theorem twist_slices (f : I → ℝ) (c : Continuous f) :
    ∃ H : Ball ≃ₜ Ball, ∀ s d, H (slice s d) = slice s (rotate (f s) d) := by
  let g (z : I × Diamond) := slice z.1 (rotate (f z.1) z.2)
  have q : IsQuotientMap g := by
    refine .of_surjective_continuous ?_ (slice_continuous.comp
      (continuous_fst.prodMk (rotate_continuous c)))
    intro x
    obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
    refine ⟨(s, rotate (-(f s)) d), ?_⟩
    change slice s (rotate _ _) = slice s d
    rw [rotate_add, add_neg_cancel, rotate_zero]
  have k (s t : I) (d e : Diamond) :
      slice s d = slice t e ↔ g (s,d) = g (t,e) := by
    simp only [g, slice_eq, rotate_rim_iff]
    constructor
    · rintro ⟨rfl, rfl | a⟩
      · exact ⟨rfl, Or.inl rfl⟩
      exact ⟨(rotate_rim _ a).trans (rotate_rim _ a).symm, Or.inr a⟩
    rintro ⟨m, rfl | a⟩
    · have h := congrArg (rotate (-(f s))) m
      rw [rotate_add, rotate_add, neg_add_cancel, rotate_zero, rotate_zero] at h
      exact ⟨h, Or.inl rfl⟩
    have l := (rotate_rim_iff (f t) e).mp (by rw [← m, rotate_rim _ a]; exact a)
    rw [rotate_rim _ a, rotate_rim _ l] at m
    exact ⟨m, Or.inr a⟩
  obtain ⟨H, e⟩ := common_quotient slice_quotient q (fun _ _ => k ..)
  exact ⟨H, fun s d => e (s,d)⟩

end Jones.Arborescent.Pillow.Geometry.SumBall
