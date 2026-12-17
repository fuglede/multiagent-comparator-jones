import ArborescentTopology.FiveCycle

/-!
# The common number of noncyclic choices is a positive multiple of five
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.FiveLetter

open Equiv Perm

variable {m : A5}

theorem unique_letter (h : Full m) (x : Solutions m) : ∃! i, x.val.val i = i := by
  apply fixed_point x.prop.1
  intro t
  have v := x.prop.2
  rw [t,mul_one] at v
  exact h.2 ((pow_eq_one_iff_of_coprime (by decide : Nat.Coprime 3 5)).mp ⟨v,h.1⟩)

def fixed (h : Full m) (x : Solutions m) : Letter := (unique_letter h x).exists.choose

theorem fixed_iff (h : Full m) (x : Solutions m) (i : Letter) : fixed h x = i ↔ x.val.val i = i := by
  have v : x.val.val (fixed h x) = fixed h x := (unique_letter h x).exists.choose_spec
  exact ⟨by rintro rfl;exact v,fun t => (unique_letter h x).unique v t⟩

theorem fixed_card (h : Full m) (i j : Letter) :
    Nat.card {x // fixed h x = i} = Nat.card {x // fixed h x = j} := by
  obtain ⟨k,rfl⟩ := h.transitive i j
  let g := m.val ^ k
  have e : g * m.val * g⁻¹ = m.val :=
    (mul_inv_eq_iff_eq_mul).mpr ((Commute.refl m.val).zpow_left k).eq
  refine Nat.card_congr (Equiv.subtypeEquiv (rename g e) ?_)
  intro x
  rw [fixed_iff,fixed_iff]
  change x.val.val i = i ↔ (g * x.val.val * g⁻¹) (g i) = g i
  simp only [Perm.mul_apply,g.injective.eq_iff]
  rw [show g⁻¹ (g i) = i from g.symm_apply_apply i]

def choices := Nat.card (Solutions exampleCycle)

theorem choices_pos : 0 < choices := by
  have := example_solution
  exact Nat.card_pos

theorem choices_dvd : 5 ∣ choices := by
  rw [choices,← Nat.card_congr (Equiv.sigmaFiberEquiv (fixed example_full)),Nat.card_sigma]
  let d := Nat.card {x // fixed example_full x = 0}
  have e : (fun i => Nat.card {x // fixed example_full x = i}) = fun _ : Letter => d :=
    funext fun _ => fixed_card example_full _ _
  rw [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact dvd_mul_right _ _

theorem choices_full (h : Full m) : Nat.card (Solutions m) = choices :=
  uniform h example_full

end Jones.Arborescent.Pillow.Geometry.FiveLetter
