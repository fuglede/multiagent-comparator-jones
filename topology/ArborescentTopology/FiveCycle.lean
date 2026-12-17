import ArborescentTopology.EvenPermutations

/-!
# Factorizations of a five-cycle into an involution and a three-cycle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

variable {m n : A5}

theorem Full.order (h : Full m) : orderOf m = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact orderOf_eq_prime h.1 h.2

theorem Full.inv (h : Full m) : Full m⁻¹ := ⟨by rw [inv_pow,h.1,inv_one],inv_ne_one.mpr h.2⟩

theorem Full.six (h : Full m) : m^6 = m := by rw [pow_succ,h.1,one_mul]

theorem Full.transitive (h : Full m) (i j : Letter) : ∃ k : ℤ, (m.val ^ k) i = j := by
  obtain ⟨c,l⟩ := full_cycle h
  have t (r) : m.val r ≠ r := Perm.mem_support.mp (by rw [Finset.eq_univ_of_card _ l];simp)
  exact c.exists_zpow_eq (t i) (t j)

theorem Full.conj (h : Full m) (k : Full n) : ∃ g : Perm Letter, g * m.val * g⁻¹ = n.val := by
  obtain ⟨a,u⟩ := full_cycle h
  obtain ⟨b,v⟩ := full_cycle k
  exact isConj_iff.mp (isConj_iff_cycleType_eq.mpr (by rw [a.cycleType,b.cycleType,u,v]))

def relabel (g : Perm Letter) : A5 ≃* A5 :=
  ((MulAut.conj g).subgroupMap _).trans (MulEquiv.subgroupCongr (by
    ext x
    rw [Subgroup.map_equiv_eq_comap_symm,Subgroup.mem_comap,MonoidHom.mem_ker,MonoidHom.mem_ker]
    change Perm.sign (g⁻¹ * x * (g⁻¹)⁻¹) = 1 ↔ _
    rw [inv_inv,map_mul,map_mul,map_inv,mul_comm ((Perm.sign g)⁻¹ * _),← mul_assoc,mul_inv_cancel,one_mul]))

abbrev Solutions (m : A5) := {x : A5 // x^2 = 1 ∧ (m*x)^3 = 1}

def rename (g : Perm Letter) (e : g * m.val * g⁻¹ = n.val) : Solutions m ≃ Solutions n :=
  Equiv.subtypeEquiv (relabel g).toEquiv (by
    have a : relabel g m = n := Subtype.ext e
    intro x
    change x^2 = 1 ∧ (m*x)^3 = 1 ↔ (relabel g x)^2 = 1 ∧ (n * relabel g x)^3 = 1
    rw [← a,← map_mul,← map_pow,← map_pow,map_eq_one_iff _ (relabel g).injective,
      map_eq_one_iff _ (relabel g).injective])

theorem uniform (h : Full m) (k : Full n) : Nat.card (Solutions m) = Nat.card (Solutions n) := by
  obtain ⟨g,e⟩ := h.conj k
  exact Nat.card_congr (rename g e)

def doubleSwap : A5 := ⟨swap 1 2 * swap 3 4,by
  rw [MonoidHom.mem_ker,map_mul,sign_swap (by decide),sign_swap (by decide)];decide⟩

def triple : A5 := ⟨swap 0 2 * swap 2 3,by
  rw [MonoidHom.mem_ker,map_mul,sign_swap (by decide),sign_swap (by decide)];decide⟩

def exampleCycle := triple * doubleSwap

theorem example_full : Full exampleCycle := by
  constructor
  · apply Subtype.ext
    apply Perm.ext
    intro i
    fin_cases i <;> rfl
  intro e
  have v := congrArg (fun x : A5 => x.val 0) e
  exact (by decide : (2 : Letter) ≠ 0) v

theorem example_solution : Nonempty (Solutions exampleCycle) := by
  have a : doubleSwap^2 = 1 := by
    apply Subtype.ext
    apply Perm.ext
    intro i
    fin_cases i <;> rfl
  refine ⟨doubleSwap,a,?_⟩
  rw [exampleCycle,mul_assoc,← pow_two,a,mul_one]
  apply Subtype.ext
  apply Perm.ext
  intro i
  fin_cases i <;> rfl

end Jones.Arborescent.Pillow.Geometry.FiveLetter
