import ArborescentTopology.Slide

/-!
# The slide rule for all marked placements, with either crossing sign
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Three

open Raw Raw.Moves Ball SumBall

theorem step_input {x : Expr} {A : Set Ball} (b : Bool) (a : Placed join (step b x) A) :
    ∃ B, Placed join x B ∧ A = action (Placed.twistMatrix b) ⟨0, 0⟩ B := by
  obtain ⟨l, D, d, rfl⟩ := (Placed.step_iff b).mp a
  let n : ℤ := if b then -1 else 1
  let k : V := ⟨l.q, l.p - n * l.q⟩
  refine ⟨_, d.translate k, ?_⟩
  rw [action_comp]
  have e : Placed.twistMatrix b = M.twist n := by cases b <;> rfl
  have t : (M.twist n).mul M.one = M.twist n := by simp [M.mul, M.one]
  have j : M.plus ((M.twist n).act k) ⟨0, 0⟩ = l := by simp [M.plus, M.twist, M.act, k]
  rw [e, t, j]

theorem slide_motion (n : ℤ) {A C : Set Ball} (B : Set Ball)
    (a : Collared A) (c : Collared C) :
    Ambient (numerator (join A B) (action (M.twist n) ⟨0, 0⟩ C))
      (numerator (join (action (M.twist n) ⟨0, -n⟩ A) B) C) := by
  have h := numerator_relative (SumBall.slide n c a) (Relative.refl B)
  exact (SumBall.cycle A B _).trans ((SumBall.cycle B _ A).trans (h.trans (SumBall.cycle C _ B)))

theorem AllClosures.slide (b : Bool) {x y z : Expr}
    (h : AllClosures join (.sum (step b x) y) z) :
    AllClosures join (.sum x y) (step b z) := by
  apply AllClosures.of_sum
  intro A B D a u d
  obtain ⟨C, c, rfl⟩ := step_input b d
  let n : ℤ := if b then -1 else 1
  have e : Placed.twistMatrix b = M.twist n := by cases b <;> rfl
  rw [e]
  have k : Placed join (step b x) (action (M.twist n) ⟨0, -n⟩ A) :=
    (Placed.step_iff _).mpr ⟨_, _, a, by rw [e]⟩
  have m := slide_motion n B (placed_collared a) (placed_collared c)
  exact (m.transport round).trans (h _ _ (putTogether k u) c)

end Jones.Arborescent.Pillow.Geometry.Three
