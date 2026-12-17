import ArborescentTopology.TwoResolutions

/-!
# The bracket span bound for a single cyclic traversal
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch CircuitOrder

namespace Bracket

variable {n : ℕ} {π : Equiv.Perm (Visit n)} {s t : Fin n → Bool}

open Raw.Laurent
open Diagram (circles)

def weight (c b : Bool) : ℤ := if c = b then 1 else -1

/-- True marks a positive crossing. The oriented smoothing (state true)
gets its writhe as the exponent of A. -/
def power (c s : Fin n → Bool) : ℤ := ∑ i, weight (c i) (s i)

def writhe (c : Fin n → Bool) : ℤ := power c (fun _ => true)

def evaluate (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (shift k : ℤ) :=
  ∑ s : Fin n → Bool,
    circles (loops π s - 1) (fun j => if j = k then 1 else 0) (shift + power c s)

def polynomial (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (k : ℤ) :=
  parity (writhe c) * evaluate π c (-3*writhe c) (-4*k)

theorem power_bound (c s t : Fin n → Bool) : power c s - power c t ≤ 2*(width s t:ℤ) := by
  rw [power,power,← Finset.sum_sub_distrib,width,← Finset.sum_boole,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  generalize c i = a
  generalize s i = b
  generalize t i = d
  cases a <;> cases b <;> cases d <;> decide

theorem loop_support (m : ℕ) (k j : ℤ)
    (a : circles m (fun u => if u = k then 1 else 0) j ≠ 0) :
    j-2*(m:ℤ) ≤ k ∧ k ≤ j+2*(m:ℤ) := by
  induction m generalizing j with
  | zero =>
    rw [circles] at a
    split at a <;> omega
  | succ m ih =>
    simp only [circles] at a
    by_cases h : circles m (fun u => if u = k then 1 else 0) (j+2) = 0
    · have := ih (j-2) (by intro g;rw [h,g] at a;omega)
      omega
    have := ih _ h
    omega

variable {c : Fin n → Bool} {r l w : ℤ}

theorem support (a : evaluate π c w r ≠ 0) :
    ∃ s, w + power c s - 2*↑(loops π s - 1) ≤ r ∧
      r ≤ w + power c s + 2*↑(loops π s - 1) := by
  obtain ⟨s,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
  exact ⟨s,loop_support _ _ _ h⟩

theorem span_A (p : Cyclic π) (a : evaluate π c w r ≠ 0) (b : evaluate π c w l ≠ 0) :
    r - l ≤ 4*(n:ℤ) := by
  obtain ⟨s,_,u⟩ := support a
  obtain ⟨t,v,_⟩ := support b
  have := power_bound c s t
  by_cases k : 0 < n
  · have := loops_pos k π s
    have := loops_pos k π t
    have := joint_bound p k s t
    omega
  have j : n = 0 := by omega
  subst n
  have h : s = t := Subsingleton.elim _ _
  have x : loops π t = 0 := by
    let : IsEmpty (Circuit π t) := ⟨fun z => by
      obtain ⟨v,_⟩ := Quot.exists_rep z
      exact Fin.elim0 v.1⟩
    simp [loops]
  rw [h] at u
  omega

theorem span (p : Cyclic π) (a : polynomial π c r ≠ 0) (b : polynomial π c l ≠ 0) :
    r - l ≤ (n:ℤ) := by
  have h := span_A p (right_ne_zero_of_mul b) (right_ne_zero_of_mul a)
  omega

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
