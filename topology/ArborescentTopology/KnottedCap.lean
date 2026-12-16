import ArborescentTopology.OneStrand

/-!
# A vertical closure on either side is a single knotted strand after a turn
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Insertion

open Topology unitInterval Ball SumBall Screen

attribute [local irreducible] Ball.pt wedge slice embed

variable {A : Set Ball}

theorem vertical_collared : Collared vertical := placed_collared Redraw.infinity

theorem rechart {A B : Set Ball} (h : Collared B) (H : Ball ≃ₜ Ball)
    (f : Fixed H) (q : ∀ x, H x ∈ flat ↔ x ∈ flat) (e : H '' A = B) : Collared A := by
  obtain ⟨K,k,m,l⟩ := h
  refine ⟨H ⁻¹' K,k.preimage H.continuous,?_,?_⟩
  · intro p
    rw [Set.mem_preimage, f]
    exact m p
  intro x a
  have b := l (H x) a
  rw [← e,H.injective.mem_set_image,q] at b
  exact b

theorem tie_cap (a : Collared A) :
    ∃ B, Relative (join A vertical) B ∧ Collared B ∧
      ∀ x, 0 ≤ (xy x).1 → (x ∈ B ↔ x ∈ vertical) := by
  have k : Continuous resize := by
    apply Continuous.subtype_mk
    fun_prop
  obtain ⟨H, f, u⟩ := retime resize k resize_strict.injective
    ((warp_end 0).symm.trans (warp_zero 1)) ((warp_end 1).symm.trans (warp_one 1))
  let B := H ⁻¹' join A vertical
  have e : H '' B = join A vertical := Set.image_preimage_eq _ H.surjective
  refine ⟨B, (Relative.of_fixed _ f e).symm,
    rechart (a.sum vertical_collared) H f ?_ e, ?_⟩
  · intro x
    obtain ⟨⟨s,d⟩,rfl⟩ := slice_onto x
    rw [u, flat_iff, flat_iff]
  intro x h
  obtain ⟨y,rfl⟩ := right_side h
  have r : H (embed true y) = embed true (embed true y) := by
    obtain ⟨⟨s,d⟩,rfl⟩ := slice_onto y
    rw [embed_slice, u, resize_last, embed_slice]
  change H (embed true y) ∈ join A vertical ↔ _
  rw [r, join_right a vertical_collared]

theorem cap_turn (a : Collared A) :
    ∃ J, OneStrand J ∧ Relative (action M.turn ⟨0,1⟩ (join A vertical)) J := by
  obtain ⟨B,h,b,e⟩ := tie_cap a
  refine ⟨_, ⟨b.marking M.turn ⟨0,1⟩ (by decide), false, ?_⟩, action_relative h _ _ (by decide)⟩
  have p : action M.turn ⟨0,1⟩ vertical = flat :=
    action_slope _ _ ⟨0,1⟩ (by decide)
  intro x k
  obtain ⟨F,z⟩ := lift_homeo (g := M.turn) (by decide) ⟨0,1⟩
  have q (C : Set Ball) : action M.turn ⟨0,1⟩ C = F '' C := by rw [z]; rfl
  obtain ⟨y,rfl⟩ := F.surjective x
  rw [← p, q, q, F.injective.mem_set_image, F.injective.mem_set_image]
  rw [z, (turn_view ..).1] at k
  exact e y (neg_nonpos.mp k)

theorem swap_shift (A : Set Ball) :
    action M.one (shiftBy true false) (join vertical A) =
      join (action M.one (shiftBy true false) A) vertical := by
  have e : action M.one (shiftBy true false) vertical = vertical :=
    action_slope _ _ ⟨0,1⟩ (by decide)
  have f := flip_attach true false false A vertical
  rw [e] at f
  exact f

theorem turn_attach (a : Collared A) (i : Bool) :
    ∃ J k, OneStrand J ∧ Relative (action M.turn k (attach i vertical A)) J := by
  cases i
  · obtain ⟨J,h,e⟩ := cap_turn a
    exact ⟨J,_,h,e⟩
  obtain ⟨J,h,e⟩ := cap_turn (a.marking M.one (shiftBy true false) (by decide))
  rw [← swap_shift, action_comp] at e
  exact ⟨J,_,h,e⟩

end Jones.Arborescent.Pillow.Geometry.Insertion
