import ArborescentTopology.NetworkLaurent

/-!
# Separation by the order of vanishing at one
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

def Order (n : ℕ) (f : ℝ → ℝ) :=
  ∃ g, Laurent g ∧ ∀ x : ℝ, x ≠ 0 → f x = (x-1)^n * g x

theorem Order.laurent (h : Order n f) : Laurent f := by
  obtain ⟨g,l,w⟩ := h
  exact (((Laurent.id.sub Laurent.one).pow n).mul l).congr w

theorem Order.zero (n : ℕ) : Order n (fun _ => 0) := ⟨_,Laurent.zero,by simp⟩

theorem Order.start (h : Laurent f) : Order 0 f := ⟨_,h,by simp⟩

theorem Order.congr (h : Order n f) (p : ∀ x : ℝ, x ≠ 0 → g x = f x) : Order n g := by
  obtain ⟨a,t,l⟩ := h
  exact ⟨a,t,fun x k => (p x k).trans (l x k)⟩

theorem Order.sub (h : Order n f) (p : Order n g) : Order n (fun x => f x - g x) := by
  obtain ⟨a,t,l⟩ := h
  obtain ⟨b,v,w⟩ := p
  exact ⟨_,t.sub v,fun x k => by dsimp only;rw [l _ k,w _ k,mul_sub]⟩

theorem Order.add (h : Order n f) (p : Order n g) : Order n (fun x => f x + g x) := by
  obtain ⟨a,t,l⟩ := h
  obtain ⟨b,v,w⟩ := p
  exact ⟨_,t.add v,fun x k => by dsimp only;rw [l _ k,w _ k,mul_add]⟩

theorem Order.mul (h : Order n f) (p : Order m g) : Order (n+m) (fun x => f x * g x) := by
  obtain ⟨a,t,l⟩ := h
  obtain ⟨b,v,w⟩ := p
  exact ⟨_,t.mul v,fun x k => by dsimp only;rw [l _ k,w _ k,pow_add,mul_mul_mul_comm]⟩

theorem Order.factor (h : Order n f) (p : Laurent g) : Order n (fun x => f x * g x) :=
  h.mul (.start p)

theorem Order.weaken (h : Order n f) (t : m ≤ n) : Order m f := by
  obtain ⟨a,p,l⟩ := h
  refine ⟨_,((Laurent.id.sub Laurent.one).pow (n-m)).mul p,fun x k => ?_⟩
  rw [l _ k,← mul_assoc,← pow_add,Nat.add_sub_of_le t]

theorem Order.vanish (h : Order n f) (t : 0 < n) : f 1 = 0 := by
  obtain ⟨_,_,p⟩ := h
  rw [p 1 one_ne_zero,sub_self,zero_pow t.ne',zero_mul]

theorem Order.step : Order 1 (fun x => x-x⁻¹) :=
  ⟨_,Laurent.one.add Laurent.inv,fun x t => by field_simp;ring⟩

theorem Laurent.integral (h : Laurent f) {z : ℤ} (k : z ≠ 0) :
    ∃ (m : ℕ) (r : ℤ), (z:ℝ)^m * f z = r := by
  obtain ⟨a,S,_,e⟩ := h
  obtain ⟨v,q⟩ := S.bddBelow
  let m := (-v).toNat
  have t : (z:ℝ) ≠ 0 := by exact_mod_cast k
  refine ⟨m,∑ j ∈ S, a j*z^(m+j:ℤ).toNat,?_⟩
  rw [e z t,Finset.mul_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j u
  have l : v ≤ j := q u
  have b : 0 ≤ (m:ℤ)+j := by unfold m;omega
  rw [Int.cast_mul,Int.cast_pow,← zpow_natCast (z:ℝ) (m+j:ℤ).toNat,Int.toNat_of_nonneg b,
    zpow_add₀ t,zpow_natCast]
  ring

theorem Order.integers (h : ∀ n : ℕ, Order n f) {z : ℤ} (p : 3 ≤ z) : f z = 0 := by
  have k : z ≠ 0 := by omega
  have t : (z:ℝ) ≠ 0 := by exact_mod_cast k
  obtain ⟨m,a,w⟩ := (h 0).laurent.integral k
  obtain ⟨g,l,u⟩ := h a.natAbs
  obtain ⟨b,r,v⟩ := l.integral k
  have cop : IsCoprime (z-1) z := ⟨-1,1,by ring⟩
  have e : (z-1)^a.natAbs ∣ a := by
    apply (cop.pow (n := b)).dvd_of_dvd_mul_left
    refine ⟨z^m*r,?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← w,← v,u _ t]
    ring
  have z0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs e
    (by rw [Int.natAbs_pow];exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) _))
  rw [z0,Int.cast_zero] at w
  exact (mul_eq_zero.mp w).resolve_left (pow_ne_zero _ t)

theorem Order.separate (h : ∀ n : ℕ, Order n f) (p : x ≠ 0) : f x = 0 := by
  obtain ⟨a,j⟩ := (h 0).laurent
  obtain ⟨b,k⟩ := Laurent.zero
  have m : a = b := by
    let y (i : ℕ) := (((i:ℤ)+3:ℤ):ℝ)
    have t : Function.Injective y := by intro i l e;simpa [y] using e
    apply j.unique k
    apply (Set.infinite_range_of_injective t).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨by unfold y;positivity,Order.integers h (z := (i:ℤ)+3) (by omega)⟩
  subst b
  exact j.equal k p

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
