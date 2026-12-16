import ArborescentTopology.TileChart

/-!
# Exact transverse double point count for every open diagram
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology unitInterval Ball SumBall

open Patch (half endpoint)

attribute [local irreducible] Ball.pt wedge slice

theorem tile_doubles (i : Bool) :
    doubles xy (switch '' crossing i) = {(0,0)} := by
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (tile_transverse i).double)
  rintro _ ⟨_, ⟨_, ⟨b, s, rfl⟩, rfl⟩, _, ⟨_, ⟨c, t, rfl⟩, rfl⟩, d, rfl, p⟩
  change xy (thread i c t) = xy (thread i b s) at p
  have n : b ≠ c := by
    rintro rfl
    obtain rfl := thread_time p
    exact d rfl
  have a : s = half := by
    cases b <;> cases c
    · exact (n rfl).elim
    · exact ((thread_equal i s t).mp p.symm).1
    · exact ((thread_equal i t s).mp p).2
    · exact (n rfl).elim
  change xy (thread i b s) = (0,0)
  rw [a, ← middle_half, middle_xy, diagonal_center]
  exact Prod.ext (zero_mul _) (zero_div _)

theorem tile_regular (i : Bool) : Regular (switch '' crossing i) 1 := by
  constructor
  · rintro _ ⟨_, ⟨b,t,rfl⟩, rfl⟩
    exact thread_thin i b t
  · rw [tile_doubles, Set.encard_singleton, Nat.cast_one]
  · rintro _ ⟨_, ⟨b,s,rfl⟩, rfl⟩ _ ⟨_, ⟨c,t,rfl⟩, rfl⟩ _ ⟨_, ⟨d,u,rfl⟩, rfl⟩ p q
    obtain rfl := thread_time (i := i) (b := b) (c := c) (s := s) (t := t) p
    obtain rfl := thread_time (i := i) (b := b) (c := d) (s := s) (t := u) q
    cases b <;> cases c <;> cases d <;> simp
  · rw [tile_doubles]
    rintro _ (rfl : _ = _)
    exact tile_transverse i

theorem horizontal_regular : Regular (switch '' flat) 0 := by
  have e (b : Bool) (t : I) :
      xy (switch (slice t (endpoint b))) = ((2*(t:ℝ)-1) * (1-1/2), sign b/2) := by
    rw [switch_slice, xy_wedge]
    simp only [SumBall.coord, norm_endpoint]
    cases b <;> norm_num [endpoint, Disk.side, sign]
  have h : Set.InjOn xy (switch '' flat) := by
    rw [flat_eq]
    rintro _ ⟨_, ⟨b,s,rfl⟩, rfl⟩ _ ⟨_, ⟨c,t,rfl⟩, rfl⟩ m
    rw [e, e] at m
    obtain ⟨p,q⟩ := Prod.mk.inj m
    have a : s = t := Subtype.ext (by linarith)
    have k : b = c := by cases b <;> cases c <;> first | rfl | norm_num [sign] at q
    rw [a,k]
  have z : doubles xy (switch '' flat) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨x,a,y,b,d,rfl,f⟩
    exact d (h a b f.symm)
  constructor
  · rw [flat_eq]
    rintro _ ⟨_, ⟨b,t,rfl⟩, rfl⟩
    have a := bound (switch (slice t (endpoint b)))
    rw [Thin]
    have k : alt (switch (slice t (endpoint b))) = 0 := by rw [switch_slice, alt_wedge]; rfl
    rw [k, abs_zero] at a ⊢
    linarith
  · rw [z, Set.encard_empty, Nat.cast_zero]
  · exact fun _ a _ b _ _ p _ => Or.inl (h a b p)
  · rw [z]
    simp

theorem open_projection (d : Diagram) :
    ∃ A, Relative d.realize A ∧ Regular A d.count := by
  induction d with
  | horizontal => exact ⟨_, Relative.of_fixed _ switch_fixed rfl, horizontal_regular⟩
  | vertical =>
    have e : action M.turn ⟨0, 1⟩ flat = slope ⟨0, 1⟩ := by
      change action M.turn _ (slope ⟨1,0⟩) = _
      rw [action_slope M.turn _ _ (by decide)]
      exact slope_sign (Or.inr rfl)
    rw [Diagram.realize, ← e]
    exact ⟨_, action_relative (Relative.of_fixed _ switch_fixed rfl) _ _ (by decide),
      horizontal_regular.rotate⟩
  | tile i => exact ⟨_, Relative.of_fixed _ switch_fixed rfl, tile_regular i⟩
  | turn d ih =>
    obtain ⟨A, h, k⟩ := ih
    exact ⟨_, action_relative h _ _ (by decide), k.rotate⟩
  | translate k d ih =>
    obtain ⟨A, h, a⟩ := ih
    exact ⟨_, action_relative h _ _ (by decide), a.translate k⟩
  | sum d e ih jh =>
    obtain ⟨A, h, a⟩ := ih
    obtain ⟨B, k, b⟩ := jh
    exact ⟨_, (join_relative h k).trans (put_relative A B), a.sum b⟩

end Jones.Arborescent.Pillow.Geometry.Screen
