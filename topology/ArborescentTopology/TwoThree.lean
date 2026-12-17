import ArborescentTopology.DetectBoundary

/-!
# A permutation representation for the two and three fibre orders
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

namespace TwoThree

def swap (i : ℤ) := if i % 3 = 0 then i + 5 else if i % 3 = 2 then i - 5 else i

def cycle (i : ℤ) := if i % 3 = 2 then i - 2 else i + 1

theorem twice (i) : swap (swap i) = i := by
  unfold swap
  split_ifs <;> omega

theorem thrice (i) : cycle (cycle (cycle i)) = i := by
  unfold cycle
  split_ifs <;> omega

def a : Equiv.Perm ℤ := ⟨swap,swap,twice,twice⟩
def b : Equiv.Perm ℤ := ⟨cycle,cycle ∘ cycle,thrice,thrice⟩

theorem two : a ^ (2 : ℤ) = 1 := by
  rw [show (2 : ℤ) = ↑(2 : ℕ) by rfl,zpow_natCast,pow_two]
  exact Equiv.ext twice

theorem three : b ^ (3 : ℤ) = 1 := by
  rw [show (3 : ℤ) = ↑(3 : ℕ) by rfl,zpow_natCast,pow_succ,pow_two]
  exact Equiv.ext thrice

theorem shift (k : ℕ) : ((b*a) ^ k) 0 = 3*(k:ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change cycle (swap _) = _
    unfold cycle swap
    split_ifs <;> omega

theorem infinite (k : ℤ) (e : (b*a) ^ k = 1) : k = 0 := by
  have t : (b*a) ^ k.natAbs = 1 := by
    rcases le_total 0 k with h|h
    · rwa [← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    rw [← zpow_natCast,Int.natCast_natAbs,abs_of_nonpos h,zpow_neg,e,inv_one]
  have z := shift k.natAbs
  rw [t,Equiv.Perm.one_apply] at z
  omega

end TwoThree

end Jones.Arborescent.Pillow.Geometry.Holonomy
