import ArborescentTopology.LaurentTests

/-!
# Real evaluations of the oriented bracket after setting x equal to minus A to the power minus two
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

open Raw.Laurent
open Diagram (circles)

def delta (x : ℝ) := x+x⁻¹

def single (w e : ℤ) (m : ℕ) (x : ℝ) :=
  ((parity w * parity e:ℤ):ℝ) * x^e * (delta x)^m

def entry (w e : ℤ) (m : ℕ) (j : ℤ) :=
  parity w * parity j * circles m (fun r => if r = -2*j then 1 else 0) (-2*e)

theorem signs (i j : ℤ) : parity (i+j) = parity i * parity j := by
  unfold parity
  split_ifs <;> omega

theorem single_step (w e : ℤ) (m : ℕ) (v : x ≠ 0) :
    single w e (m+1) x = single (w+1) (e-1) m x + single (w+1) (e+1) m x := by
  have a : parity 1 = -1 := rfl
  have b : parity (-1) = -1 := rfl
  unfold single delta
  rw [pow_succ,sub_eq_add_neg,signs w,signs e,signs e,a,b,
    zpow_add₀ v,zpow_add₀ v,zpow_one,zpow_neg_one]
  push_cast
  ring

theorem entry_step (w e : ℤ) (m : ℕ) :
    entry w e (m+1) = fun j => entry (w+1) (e-1) m j + entry (w+1) (e+1) m j := by
  funext j
  unfold entry
  rw [circles,signs w,show parity 1 = -1 from rfl,show -2*(e-1) = -2*e+2 by ring,
    show -2*(e+1) = -2*e-2 by ring]
  ring

variable {f : ℝ → ℝ} {a : ℤ → ℤ}

theorem Expands.congr (h : Expands f a) {g : ℝ → ℝ}
    (l : ∀ x : ℝ, x ≠ 0 → g x = f x) : Expands g a := by
  obtain ⟨S,u,e⟩ := h
  exact ⟨S,u,fun x t => (l x t).trans (e x t)⟩

theorem expands_single (w e : ℤ) (m : ℕ) : Expands (single w e m) (entry w e m) := by
  induction m generalizing w e with
  | zero =>
    have h : entry w e 0 = fun j => if e = j then parity w * parity e else 0 := by
      funext j
      simp only [entry,circles]
      split_ifs <;> first | omega | simp_all
    rw [h]
    exact (Expands.mono _ _).congr (by simp [single])
  | succ m ih =>
    rw [entry_step]
    apply ((ih _ _).add (ih _ _)).congr
    exact fun _ v => single_step _ _ _ v

def exponent (c s : Bool) : ℤ :=
  if c then (if s then 1 else 2) else (if s then -1 else -2)

def degree (c s : Fin n → Bool) := ∑ i, exponent (c i) (s i)

def localWeight (x : ℝ) (c s : Bool) :=
  if s then (if c then x else x⁻¹) else (if c then -(x^2) else -(x⁻¹^2))

theorem exponent_eq (c s : Fin n → Bool) :
    -2 * degree c s = -3 * writhe c + power c s := by
  rw [degree,writhe,power,power,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases c i <;> cases s i <;> rfl

theorem local_eq (c s : Bool) (x : ℝ) :
    localWeight x c s =
      ((parity (weight c true) * parity (exponent c s) : ℤ):ℝ) * x^(exponent c s) := by
  cases c <;> cases s <;> norm_num [localWeight,weight,exponent,parity,zpow_neg,inv_pow]

theorem prod_weight (h : x ≠ 0) (c s : Fin n → Bool) :
    ∏ i, localWeight x (c i) (s i) = ((parity (writhe c) * parity (degree c s):ℤ):ℝ) *
      x^(degree c s) := by
  suffices ∀ S : Finset (Fin n), ∏ i ∈ S, localWeight x (c i) (s i) =
      ((parity (∑ i ∈ S, weight (c i) true) * parity (∑ i ∈ S, exponent (c i) (s i)):ℤ):ℝ) *
        x^(∑ i ∈ S, exponent (c i) (s i)) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp [parity]
  | @insert i S k ih =>
    rw [Finset.prod_insert k,ih,local_eq,Finset.sum_insert k,Finset.sum_insert k,
      signs,signs (exponent _ _),zpow_add₀ h]
    push_cast
    ring

def stateValue (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (x : ℝ) :=
  ∑ s : Fin n → Bool, (∏ i, localWeight x (c i) (s i)) * (delta x)^(loops π s - 1)

def stateCoeff (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (j : ℤ) :=
  parity (writhe c) * parity j * evaluate π c (-3*writhe c) (-2*j)

theorem expands_state (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) :
    Expands (stateValue π c) (stateCoeff π c) := by
  have t := Expands.sum (fun s => expands_single (writhe c) (degree c s) (loops π s - 1))
  have g : stateCoeff π c = fun j =>
      ∑ s, entry (writhe c) (degree c s) (loops π s - 1) j := by
    funext j
    simp only [entry,exponent_eq,stateCoeff,evaluate,Finset.mul_sum]
  rw [g]
  exact t.congr (by intro x h;simp only [stateValue,prod_weight h,single])

theorem even_term (π : Equiv.Perm (Visit n)) (c : Fin n → Bool) (k) :
    stateCoeff π c (2*k) = polynomial π c k := by
  have t : parity (2*k) = 1 := by unfold parity;split <;> omega
  rw [stateCoeff,t,mul_one,show -2*(2*k) = -4*k by ring]
  rfl

theorem interpolate (t : {x : ℝ | x ≠ 0 ∧ stateValue π c x = stateValue τ d x}.Infinite) :
    polynomial π c = polynomial τ d := by
  have k := (expands_state _ _).unique (expands_state _ _) t
  funext j
  rw [← even_term,← even_term,k]

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
