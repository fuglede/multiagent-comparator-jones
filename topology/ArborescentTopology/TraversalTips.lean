import ArborescentTopology.LabeledGaps

/-!
# Identifying each end of a crossing with its incident interval
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open LocalCrossing

variable {K : Set RoundThree} {n : ℕ} {D : Crossings K n} {e : Angle ≃ₜ K}
variable {U : Strands α K} {π : Equiv.Perm (Visit n)}

def endEdge (π : Equiv.Perm (Visit n)) (v : Visit n) (outgoing : Bool) :=
  if outgoing then v else π.symm v

namespace Reading

variable (R : Reading U D e)

theorem at_ends (π : Equiv.Perm (Visit n)) (i b) :
    U.run i b (orient (R.way i b) 0) ∈ pathEdge D e π (π.symm (R.visit i b)) ∧
    U.run i b (orient (R.way i b) 1) ∈ pathEdge D e π (R.visit i b) := by
  obtain ⟨l,c,d,g⟩ := R.direct i b
  have t (r) : (e (phase (l r))).val = U.run i b (orient (R.way i b) r) :=
    congrArg Subtype.val (g r)
  have m : phase (l half) = D.index e (R.visit i b) := by
    apply e.injective
    apply Subtype.ext
    rw [t,orient_half,R.center]
  have u (r : I) (a : r ≠ half) : ∀ w, phase (l r) ≠ D.index e w := by
    rw [← e.symm_apply_apply (phase (l r))]
    apply (R.cut_iff _).mp
    rw [t]
    exact U.on_cut (fun q => a ((LocalCrossing.orient (R.way i b)).injective (q.trans (orient_half _).symm))) i b
  exact ⟨⟨_,entry_interval c d m u,t _⟩,⟨_,exit_interval c d m u,t _⟩⟩

def outgoing (i : α) (b d : Bool) := d == R.way i b

theorem at_tip (π : Equiv.Perm (Visit n)) (i b d) :
    U.run i b (bit d) ∈ pathEdge D e π (endEdge π (R.visit i b) (R.outgoing i b d)) := by
  obtain ⟨a,k⟩ := R.at_ends π i b
  unfold outgoing
  cases h : R.way i b <;> rw [h] at a k <;> cases d
  · have j : orient false 1 = bit false := by exact symm_one
    rwa [j] at k
  · have j : orient false 0 = bit true := by exact symm_zero
    rwa [j] at a
  · exact a
  exact k

def direction (i : α) : Bool := R.way i false ^^ R.way i true

def convert : (α → Bool) ≃ (Fin n → Bool) where
  toFun s j := s (R.number.symm j) == R.direction (R.number.symm j)
  invFun u i := u (R.number i) == R.direction i
  left_inv s := by
    funext i
    simp only [R.number.symm_apply_apply]
    cases s i <;> cases R.direction i <;> rfl
  right_inv s := by
    funext i
    simp only [R.number.apply_symm_apply]
    cases s i <;> cases R.direction (R.number.symm i) <;> rfl

theorem converted (s : α → Bool) (i) :
    R.convert s (R.number i) = (s i == R.direction i) := by
  simp [convert]

theorem next_out (s : α → Bool) (i b d) :
    R.outgoing i (!b) (if s i then d else !d) =
      (R.outgoing i b d ^^ R.convert s (R.number i)) := by
  rw [R.converted]
  unfold outgoing direction
  cases b <;> simp only [Bool.not_false,Bool.not_true] <;> cases d <;> cases s i <;> cases R.way i false <;> cases R.way i true <;> rfl

theorem across (i b) :
    R.visit i (!b) = (R.number i, !(b ^^ R.swap i)) := by
  unfold visit
  cases b <;> cases R.swap i <;> rfl

end Reading

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
