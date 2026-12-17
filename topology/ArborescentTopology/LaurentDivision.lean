import ArborescentTopology.NetworkSkein

/-!
# Removing factors which do not vanish at one
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

variable {α : Type}

variable {ι κ : Type}

variable {f g : ℝ → ℝ} {a b : ℤ → ℤ}

theorem Laurent.off (h : Laurent f) (p : Laurent g) (r : ∀ x : ℝ, x ≠ 0 → x ≠ 1 → f x = g x)
    (t : x ≠ 0) : f x = g x := by
  obtain ⟨a,j⟩ := h
  obtain ⟨b,k⟩ := p
  have m : a = b := by
    let y (i : ℕ) := (i:ℝ)+2
    have d : Function.Injective y := by intro i l e;simpa [y] using e
    apply j.unique k
    apply (Set.infinite_range_of_injective d).mono
    rintro _ ⟨i,rfl⟩
    have a : 0 < y i := by unfold y;positivity
    exact ⟨a.ne',r _ a.ne' (by unfold y;linarith [Nat.cast_nonneg (α := ℝ) i])⟩
  subst b
  exact j.equal k t

theorem Laurent.constant (k : ℤ) : Laurent (fun _ => (k:ℝ)) := (mono k 0).congr (by simp)

theorem Order.power (k : ℤ) : Order 1 (fun x => x^k - 1) := by
  have p (j : ℕ) : Order 1 (fun x => x^j - 1) := by
    induction j with
    | zero => simpa only [pow_zero,sub_self] using Order.zero 1
    | succ j ih =>
      have q : Order 1 (fun x => x-1) := ⟨_,Laurent.one,by simp⟩
      exact ((ih.factor Laurent.id).add q).congr (fun _ _ => by rw [pow_succ];ring)
  rcases k with j|j
  · simpa only [Int.ofNat_eq_natCast,zpow_natCast] using p j
  refine ((p (j+1)).factor ((Laurent.inv.pow (j+1)).neg)).congr ?_
  intro x t
  change x^(-((j+1:ℕ):ℤ)) - 1 = _
  rw [zpow_neg,zpow_natCast,inv_pow]
  have z := pow_ne_zero (j+1) t
  field_simp
  ring

theorem Laurent.first (h : Laurent f) : Order 1 (fun x => f x - f 1) := by
  obtain ⟨a,S,_,u⟩ := h
  have q (T : Finset ℤ) : Order 1 (fun x => ∑ j ∈ T, (x^j - 1) * (a j:ℝ)) := by
    induction T using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Order.zero 1
    | @insert i T k ih =>
      simp only [Finset.sum_insert k]
      exact ((Order.power i).factor (.constant _)).add ih
  apply (q S).congr
  intro x t
  rw [u _ t,u _ one_ne_zero,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [one_zpow];ring

theorem Laurent.factor (h : Laurent f) (p : f 1 = 0) : Order 1 f :=
  h.first.congr (by simp [p])

theorem Order.cancel (p : Laurent f) (q : Laurent g) (t : g 1 ≠ 0)
    (h : Order n (fun x => f x * g x)) : Order n f := by
  induction n with
  | zero => exact Order.start p
  | succ n ih =>
    obtain ⟨l,a,r⟩ := ih (h.weaken (Nat.le_succ n))
    obtain ⟨v,b,u⟩ := h
    have e : l 1 * g 1 = (1-1) * v 1 := by
      refine (a.mul q).off ((Laurent.id.sub Laurent.one).mul b) ?_ one_ne_zero
      intro x i j
      have m := u x i
      dsimp only at m
      rw [r x i,pow_succ,mul_assoc,mul_assoc] at m
      exact mul_left_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr j)) m
    rw [sub_self,zero_mul] at e
    obtain ⟨w,b',z⟩ := a.factor ((mul_eq_zero.mp e).resolve_right t)
    exact ⟨w,b',fun x j => by rw [r x j,z x j,pow_one,pow_succ,mul_assoc]⟩

theorem Order.squares (p : Laurent f) (q : Laurent g) (t : f 1 + g 1 ≠ 0)
    (h : Order n (fun x => f x ^ 2 - g x ^ 2)) : Order n (fun x => f x - g x) :=
  Order.cancel (p.sub q) (p.add q) t (h.congr (by intro _ _;ring))

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
