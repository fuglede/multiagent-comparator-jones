import ArborescentTopology.TriangleTable

/-!
# The two-generator binary relations force order at most 120
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

namespace TrianglePair

variable {G : Type} [Group G] {t q : G}

def form (t q x : G) := ∃ i : Fin 12, ∃ n : ℤ, x = q^n * rep t q i

def preserves (f : G → Prop) : Subgroup G where
  carrier := {g | ∀ x, f x ↔ f (x*g)}
  one_mem' := fun x => by rw [mul_one]
  mul_mem' {a b} h j := fun x => (h x).trans (by rw [← mul_assoc];exact j _)
  inv_mem' {a} h := fun x => by simpa using (h (x*a⁻¹)).symm

theorem periodic {a : G} {n : ℕ} (p : a^(n+1) = 1) {f : G → Prop}
    (h : ∀ x, f x → f (x*a)) : a ∈ preserves f := by
  intro x
  refine ⟨h x,fun v => ?_⟩
  have t (m : ℕ) : f (x*a*a^m) := by
    induction m with
    | zero => simpa
    | succ m ih => rw [pow_succ,← mul_assoc]; exact h _ ih
  simpa only [mul_assoc,← pow_succ',p,mul_one] using t n

theorem step {a : G} (h : ∀ i, ∃ j, ∃ n : ℤ, rep t q i*a = q^n * rep t q j) :
    ∀ x, form t q x → form t q (x*a) := by
  rintro _ ⟨i,n,rfl⟩
  obtain ⟨j,m,e⟩ := h i
  exact ⟨j,n+m,by rw [mul_assoc,e,zpow_add,mul_assoc]⟩

variable (h : TrianglePair t q)
include h

theorem fourth : t^4 = 1 := by
  rw [show t^4 = t^2*t^2 from pow_add t 2 2,_root_.sq t,h.sq,← zpow_add]
  change q^(-(10:ℕ):ℤ) = 1
  rw [zpow_neg,zpow_natCast,h.tenth,inv_one]

theorem normal_form (x : G) : form t q x := by
  have a : t ∈ preserves (form t q) := periodic (n := 3) h.fourth (step h.step_t)
  have b : q ∈ preserves (form t q) := periodic (n := 9) h.tenth (step h.step_q)
  have d : form t q 1 := ⟨0,0,by rw [zpow_zero,one_mul];rfl⟩
  simpa only [one_mul] using (h.gen _ a b x 1).mp d

theorem onto : Function.Surjective (fun z : Fin 12 × Fin 10 => q^z.2.val * rep t q z.1) := by
  intro x
  obtain ⟨i,n,rfl⟩ := h.normal_form x
  have e : q^(n%10) = q^n := by
    calc
      _ = q^(n%10+10*(n/10)) := by rw [zpow_add,zpow_mul,zpow_ofNat,h.tenth,one_zpow,mul_one]
      _ = _ := by rw [Int.emod_add_mul_ediv]
  refine ⟨(i,⟨(n%10).toNat,by omega⟩),?_⟩
  dsimp only
  rw [← zpow_natCast,Int.toNat_of_nonneg (by omega),e]

end TrianglePair

theorem Binary.bound {G : Type} [Group G] {a b : G} (p : Binary a b) :
    Finite G ∧ Nat.card G ≤ 120 := by
  have h := p.change.onto
  exact ⟨Finite.of_surjective _ h,by
    simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_surjective _ h⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
