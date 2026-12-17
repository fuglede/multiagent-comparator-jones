import ArborescentTopology.DualTurns

/-!
# The directed circuits of the oriented smoothing
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open scoped Classical
open Module

variable {n : ℕ} {R : Type} {π : Equiv.Perm (Visit n)} {v : Visit n}

variable {S : Set (Visit n)}

/-- At the next crossing continue along the other outgoing strand.
This is the oriented (Seifert) smoothing. -/
def smooth (π : Equiv.Perm (Visit n)) : Equiv.Perm (Visit n) where
  toFun v := ((π v).1,!(π v).2)
  invFun v := π.symm (v.1,!v.2)
  left_inv v := by simp
  right_inv v := by simp

abbrev SeifertCycle (π : Equiv.Perm (Visit n)) :=
  Quotient (Equiv.Perm.SameCycle.setoid (smooth π))

def circleOf (π : Equiv.Perm (Visit n)) (v : Visit n) : SeifertCycle π :=
  Quotient.mk _ v

def seifertCount (π : Equiv.Perm (Visit n)) := Nat.card (SeifertCycle π)

theorem circle_onto (π : Equiv.Perm (Visit n)) : Function.Surjective (circleOf π) :=
  Quotient.mk_surjective

theorem circle_turn (π : Equiv.Perm (Visit n)) (v) : circleOf π (smooth π v) = circleOf π v :=
  Quotient.sound ((Equiv.Perm.SameCycle.refl (smooth π) v).apply_left)

theorem circle_end (π : Equiv.Perm (Visit n)) (i b) :
    circleOf π (π.symm (i,b)) = circleOf π (i,!b) := by
  rw [← circle_turn π (π.symm (i,b))]
  simp [smooth]

theorem circle_constant {α : Type} (f : Visit n → α) (a : ∀ v, f v = f (smooth π v))
    {v w} (h : circleOf π v = circleOf π w) : f v = f w := by
  obtain ⟨i,rfl⟩ := (show (smooth π).SameCycle v w from Quotient.exact h).exists_nat_pow_eq
  clear h
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ']
    exact ih.trans (a _)

theorem Feedback.surjects (p : Feedback π S) :
    Function.Surjective (fun v : S => circleOf π v.val) := by
  intro x
  obtain ⟨v,rfl⟩ := circle_onto π x
  let M := {i : Fin n | ∃ b, circleOf π (i,b) = circleOf π v}
  obtain ⟨i,⟨b,h⟩,l⟩ := p M ⟨v.1,v.2,rfl⟩
  let u := π.symm (i,!b)
  have t : circleOf π u = circleOf π v := by
    unfold u
    rw [circle_end,Bool.not_not,h]
  have k : u.1 ∈ M := ⟨u.2,t⟩
  exact ⟨⟨u,(l (!b)).resolve_right (fun g => g k)⟩,t⟩

theorem Feedback.count (p : Feedback π S) : seifertCount π ≤ S.ncard := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective _ p.surjects

end Jones.Arborescent.Pillow.Geometry.Screen
