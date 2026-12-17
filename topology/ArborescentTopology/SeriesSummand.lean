import ArborescentTopology.RoundCovers

/-!
# One summand in every collared decomposition of an example has spherical branched cover
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Brown

open Topology Filter unitInterval Three

open Branched Comparison Ball Direct Graph SumBall

attribute [local instance] Branched.two_pos

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    {A B : Set Ball} {n p : ℕ} {r : W → RoundThree} {τ : W → W}
    {L M : Set RoundThree}

theorem family_half (a : 0 < n) (k : p ≤ n)
    (d : BranchMap r τ (Diagram.Series.knot n p)) (j : Charts.Standard τ)
    (u : StandardNear A poles) (v : StandardNear B poles)
    {e : RoundThree ≃ₜ RoundThree} (b : e '' halves A B = Diagram.Series.knot n p) :
    HasRoundCover (halves A rays) ∨ HasRoundCover (halves rays B) := by
  have t := d.transport e.symm
  rw [← b,Screen.image_inverse] at t
  obtain ⟨_,⟨F⟩⟩ := bridge u v t j
  let G := Comparison.reference F.bound
  have := side_compact t false
  have := side_compact t true
  have := side_compact surface_cover false
  have := side_compact surface_cover true
  have s (i) [SimplyConnectedSpace (sideOf (e.symm ∘ r) i)] :
      ∃ g : sideOf (e.symm ∘ r) i ≃ₜ Ball, ∀ z, g (F.edge i z) = pt 1 z :=
    family_disk_side a k d j Grid.in_disk (lifted_side F t i) F.middle_embed
  rcases family_sphere a k d j F.middle_embed (side_closed t false) (side_closed t true)
    (lifted_union _) (Set.ext (F.middle_iff t)) with h|h
  · obtain ⟨f,w⟩ := s false
    obtain ⟨l⟩ := restored_round (restore_first F t) f w
    have q := restore_halves F t G surface_cover u v radial_edge radial_edge
    exact .inl (round_cover q (crossed_standard F G t surface_cover q j ProductSphere.standard) l)
  obtain ⟨f,w⟩ := s true
  obtain ⟨l⟩ := restored_round (restore_second F t) f w
  have q := restore_halves G surface_cover F t radial_edge radial_edge u v
  exact .inr (round_cover q (crossed_standard G F surface_cover t q ProductSphere.standard j) l)

theorem family_round_summand (a : 0 < n) (k : p ≤ n)
    (t : BallSum (Diagram.Series.knot n p) L M) : HasRoundCover L ∨ HasRoundCover M := by
  let P : Diagram.Presentation (Diagram.Series.knot n p) :=
    ⟨Diagram.Series.left n p,Diagram.Series.right,Screen.ambient_refl _⟩
  obtain ⟨c,_,_,d,_,j⟩ := Charts.standard_cover P
  have := c.separated
  have := c.compact
  obtain ⟨_,A,B,e,f,g,u,v,w,l,m⟩ := t
  rcases family_half a k d j u v w with h|h
  · exact .inl (l ▸ h.move f)
  have q := h.move swapBalls
  rw [swap_halves] at q
  exact .inr (m ▸ q.move g)

end Jones.Arborescent.Pillow.Geometry.Brown
