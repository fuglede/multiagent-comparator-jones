import ArborescentTopology.TorusOccurrences

/-!
# Possible orders and fixed points of even permutations on five letters
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

abbrev Letter := Fin 5
abbrev A5 := ↥(Perm.sign (α := Letter)).ker

theorem parts {s : Multiset ℕ} (a : ∀ i ∈ s, 2 ≤ i)
    (b : s.sum ≤ 5) (k : (-1 : ℤˣ) ^ (s.sum+s.card) = 1) :
    s = 0 ∨ s = {2,2} ∨ s = {3} ∨ s = {5} := by
  have u := Multiset.card_nsmul_le_sum a
  rw [smul_eq_mul] at u
  induction s using Multiset.induction_on with
  | empty => exact .inl rfl
  | cons i s _ =>
    have l := a i (Multiset.mem_cons_self ..)
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.sum_cons,Multiset.sum_zero,Multiset.card_cons,Multiset.card_zero] at k b
      have : i ≤ 5 := by omega
      interval_cases i <;> first | contradiction | simp
    | cons j s _ =>
      have t := a j (Multiset.mem_cons_of_mem (Multiset.mem_cons_self ..))
      simp only [Multiset.card_cons] at u
      have z : s = 0 := Multiset.card_eq_zero.mp (by omega)
      subst s
      simp only [Multiset.sum_cons,Multiset.sum_zero,Multiset.card_cons,Multiset.card_zero] at k b
      have w : i+j=4 ∨ i+j=5 := by omega
      rcases w with v|v
      · rw [show i=2 by omega,show j=2 by omega]
        exact .inr (.inl rfl)
      rw [show i+(j+0)+(0+1+1)=7 by omega] at k
      contradiction

theorem types (a : A5) :
    a.val.cycleType = 0 ∨ a.val.cycleType = {2,2} ∨ a.val.cycleType = {3} ∨
      a.val.cycleType = {5} := by
  have k : Perm.sign a.val = 1 := a.prop
  rw [sign_of_cycleType] at k
  exact parts (fun _ => two_le_of_mem_cycleType) (by simpa [Letter] using a.val.sum_cycleType_le) k

theorem orders (a : A5) : orderOf a = 1 ∨ orderOf a = 2 ∨ orderOf a = 3 ∨ orderOf a = 5 := by
  rw [← Subgroup.orderOf_coe,← lcm_cycleType]
  rcases types a with h|h|h|h <;> rw [h] <;> decide

theorem powers (a : A5) : a^2 = 1 ∨ a^3 = 1 ∨ a^5 = 1 := by
  have u := pow_orderOf_eq_one a
  rcases orders a with h|h|h|h <;> rw [h] at u <;> try first | exact .inl u | exact .inr (.inl u) | exact .inr (.inr u)
  rw [pow_one] at u
  simp [u]

theorem fixed_point {a : A5} (h : a^2 = 1) (k : a ≠ 1) : ∃! x, a.val x = x := by
  have l := orderOf_eq_prime h k
  rw [← Subgroup.orderOf_coe,← lcm_cycleType] at l
  have t : a.val.cycleType = {2,2} := by
    rcases types a with t|t|t|t <;> rw [t] at l <;> first | exact t | contradiction
  have f := a.val.card_fixedPoints
  rw [t] at f
  obtain ⟨x,e⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card (Function.fixedPoints a.val) = 1 by
    rw [f];rfl)
  exact ⟨x,x.prop,fun i r => congrArg Subtype.val (e ⟨i,r⟩)⟩

abbrev Full (m : A5) := m^5 = 1 ∧ m ≠ 1

theorem full_cycle {m : A5} (h : Full m) : m.val.IsCycle ∧ m.val.support.card = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have v := orderOf_eq_prime h.1 h.2
  rw [← Subgroup.orderOf_coe] at v
  have a : m.val.IsCycle :=
    isCycle_of_prime_order' (by rw [v];decide) (by rw [v];decide)
  exact ⟨a,a.orderOf.symm.trans v⟩

end Jones.Arborescent.Pillow.Geometry.FiveLetter
