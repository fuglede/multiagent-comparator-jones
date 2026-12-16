import ArborescentTopology.Pieces

/-!
# The loop created in the sum of two vertical resolutions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Resolution

open Topology unitInterval Ball SumBall

open Patch (half endpoint)

attribute [local irreducible] Ball.pt slice embed

def Inside (S : Set Ball) := ∀ p, pt 1 p ∉ S

theorem Inside.embed_image {S} (h : Inside S) (i : Bool) : Inside (embed i '' S) := by
  rintro p ⟨x, a, e⟩
  obtain ⟨q, rfl⟩ := embed_boundary _ _ ⟨p, e.symm⟩
  exact h q a

theorem Inside.cone_image {S} (h : Inside S) (f : Boundary ≃ₜ Boundary) :
    Inside (coneMap f '' S) := by
  rintro p ⟨x, a, e⟩
  obtain ⟨q, rfl⟩ := f.surjective p
  rw [← coneMap_pt] at e
  exact h q ((coneMap f).injective e ▸ a)

theorem mirror_twice (x) : mirror (mirror x) = x := by
  obtain ⟨⟨s, d⟩, rfl⟩ := slice_onto x
  rw [reflect_slice, reflect_slice, symm_symm]

theorem mirror_join (A B) : mirror '' join A B = join (mirror '' B) (mirror '' A) := by
  have v (x) : mirror (embed true x) = embed false (mirror x) := by
    simpa only [mirror_twice] using congrArg mirror (embed_mirror (mirror x))
  rw [join, join, Set.image_union, Set.union_comm]
  simp only [Set.image_image, v, ← embed_mirror]

theorem avoids_opposite (i : Bool) (d : Patch.Diamond) :
    pt 1 (disk (!i) d) ∉ physical i := by
  suffices h : pt 1 (disk true d) ∉ physical false by
    cases i
    · exact h
    · intro a
      have e : mirror (pt 1 (disk false d)) ∈ mirror '' physical true :=
        ⟨_, a, rfl⟩
      rw [physical_mirror, coneMap_pt, reflect_disk] at e
      exact h e
  intro a
  obtain ⟨s, u, hs, hu, e⟩ := cap_position a
  rw [← slice_end, slice_eq] at e
  rcases e.2 with m | m
  · rw [m] at hs
    change (1 : ℝ) ≤ 1 / 4 at hs
    norm_num at hs
  · linarith

theorem inner_inside (i : Bool) : Inside (embed i '' physical (!i)) := by
  rintro p ⟨x, a, e⟩
  obtain ⟨q, rfl⟩ := embed_boundary _ _ ⟨p, e.symm⟩
  rcases a with ⟨t, h⟩ | ⟨r, _, b, h⟩
  · have u := congrArg (fun r : I => (r : ℝ)) (pt_eq.mp h).1
    norm_num [half] at u
  obtain ⟨rfl, m⟩ := pt_eq.mp h
  rcases m with m | rfl
  · exact one_ne_zero m
  rw [(ends i b).2] at e
  have h := slice_boundary.mp ⟨p, e.symm⟩
  rw [norm_endpoint] at h
  rcases h with m | m | m
  · have u := congrArg (fun r : I => (r : ℝ)) m
    norm_num [half] at u
  · have u := congrArg (fun r : I => (r : ℝ)) m
    norm_num [half] at u
  · norm_num at m

def inner := join (physical true) (physical false)

def outer := join (physical false) (physical true)

theorem inner_piece : Piece inner := by
  refine ((physical_piece true).image (embed_embedding false).continuous).union
    ((physical_piece false).image (embed_embedding true).continuous) ?_
  exact ⟨slice half (endpoint false), ⟨_, physical_end true false, (ends false false).2⟩,
    ⟨_, physical_end false false, (ends true false).2⟩⟩

theorem inner_interior : Inside inner := by
  rintro p (a | a)
  · exact inner_inside false p a
  · exact inner_inside true p a

theorem outer_disjoint : Disjoint outer inner := by
  rw [outer, inner, join, join, Set.disjoint_union_left,
    Set.disjoint_union_right, Set.disjoint_union_right]
  refine ⟨⟨mapped_disjoint (embed_embedding false).injective caps_apart, ?_⟩,
    ⟨?_, mapped_disjoint (embed_embedding true).injective caps_apart.symm⟩⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, a, rfl⟩ ⟨y, _, h⟩
    obtain ⟨d, rfl, _⟩ := (embed_meet x y).mp h.symm
    exact avoids_opposite false d a
  · rw [Set.disjoint_left]
    rintro _ ⟨y, a, rfl⟩ ⟨x, _, h⟩
    obtain ⟨d, _, rfl⟩ := (embed_meet x y).mp h
    exact avoids_opposite true d a

theorem outer_relative : Relative (slope ⟨0, 1⟩) outer := by
  rw [vertical_join, outer, ← show mirror '' physical false = physical true from physical_mirror false,
    physical_cap]
  exact join_relative cap_resize.symm (cap_resize.symm.coneMap_image _)

theorem vertical_loop : join (slope ⟨0, 1⟩) (slope ⟨0, 1⟩) = outer ∪ inner := by
  simp only [vertical_caps, join, outer, inner, Set.image_union]
  ac_rfl

end Jones.Arborescent.Pillow.Geometry.Resolution
