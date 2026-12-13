import Proofs.JonesPowerSums

/-!
# Finite tests on an arithmetic progression

Eliminate one unwanted eigenvalue power at a time by subtracting a
multiple of the previous equation from each test. In particular tests
at 1, 1+N, ... isolate the sum in each fiber of the N-th power map.
-/

namespace Jones.PowerSums

open Lean.Grind FiniteRingSum
variable {K : Type} [CommRing K] [DecidableEq K]

def CancelMul (K : Type) [CommRing K] : Prop :=
  ∀ a b : K, a ≠ 0 → b*a = 0 → b = 0

def groupSum (l : List K) (key f : K → K) (a : K) : K :=
  sumOver l (fun x => if key x = a then f x else 0)

def test (l : List K) (key f : K → K) (i : Nat) : K :=
  sumOver l (fun x => f x * (key x)^i)

omit [DecidableEq K] in
private theorem sums_eq (l : List K) (f g : K → K) (h : ∀ x ∈ l, f x = g x) :
    sumOver l f = sumOver l g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change f x + sumOver l f = g x + sumOver l g
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [h.1, ih h.2]

omit [DecidableEq K] in
private theorem diff (l : List K) (key f : K → K) (u : K) (i : Nat) :
    test l key (fun x => f x * (key x-u)) i =
      test l key f (i+1) - test l key f i*u := by
  induction l with
  | nil => simp [test, sumOver]; grind
  | cons y l ih =>
    change f y*(key y-u)*(key y)^i + test l key (fun x => f x*(key x-u)) i =
      f y*(key y)^(i+1) + test l key f (i+1) - (f y*(key y)^i + test l key f i)*u
    rw [ih, Semiring.pow_succ]
    grind only

private theorem scale_group (l : List K) (key f : K → K) (a u : K) :
    groupSum l key (fun x => f x * (key x-u)) a = groupSum l key f a * (a-u) := by
  unfold groupSum
  rw [← sumOver_mul]
  apply sums_eq
  intro x _
  split <;> grind

private theorem isolate (cancel : CancelMul K) (l : List K) (key : K → K)
    (a : K) (others : List K) (f : K → K)
    (cover : ∀ x ∈ l, key x ≠ a → f x ≠ 0 → x ∈ others)
    (checks : ∀ i ≤ others.length, test l key f i = 0) :
    groupSum l key f a = 0 := by
  induction others generalizing f with
  | nil =>
    rw [← checks 0 (by omega)]
    apply sums_eq
    intro x hx
    by_cases h : key x = a
    · simp [h, Semiring.pow_zero, Semiring.mul_one]
    · have h0 : f x = 0 := by
        apply Classical.byContradiction
        intro hn
        exact List.not_mem_nil (cover x hx h hn)
      simp [h,h0,Semiring.zero_mul]
  | cons y others ih =>
    by_cases h : key y = a
    · apply ih f _ (fun i hi => checks i (by simp; omega))
      intro x hx hk hf
      rcases List.mem_cons.mp (cover x hx hk hf) with eq|tail
      · exact (hk (eq ▸ h)).elim
      · exact tail
    · apply cancel (a-key y) _ (by grind)
      rw [← scale_group]
      apply ih
      · intro x hx hk hf
        have nz : f x ≠ 0 := by grind
        rcases List.mem_cons.mp (cover x hx hk nz) with eq|tail
        · subst x
          exact (hf (by grind)).elim
        · exact tail
      · intro i hi
        rw [diff, checks (i+1) (by simp; omega), checks i (by simp; omega)]
        grind

theorem finite_groups (cancel : CancelMul K) (l : List K) (key f : K → K)
    (checks : ∀ i < l.length, test l key f i = 0) (a : K) :
    groupSum l key f a = 0 := by
  by_cases hit : ∃ y ∈ l, key y = a
  · obtain ⟨y,hy,eq⟩ := hit
    apply isolate cancel l key a (l.erase y) f
    · intro x hx hk _
      exact (List.mem_erase_of_ne (by intro h; exact hk (h ▸ eq))).mpr hx
    · intro i hi
      have := List.length_pos_of_mem hy
      rw [List.length_erase_of_mem hy] at hi
      exact checks i (by omega)
  · rw [← sumOver_zero (K := K) l]
    apply sums_eq
    intro x hx
    simp [show key x ≠ a from fun h => hit ⟨x,hx,h⟩]

omit [DecidableEq K] in
private theorem progression (l : List K) (N i : Nat) :
    test l (fun x => x^N) (fun x => x) i = powers l (1+N*i) := by
  have pow (x : K) : (x^N)^i = x^(N*i) := by
    induction i with
    | zero => simp [Semiring.pow_zero]
    | succ i ih => rw [Semiring.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x*(x^N)^i + test l (fun x => x^N) (fun x => x) i = _
    rw [ih, pow, powers, Semiring.pow_add, Semiring.pow_one]

theorem finite_progression (cancel : CancelMul K) (l : List K) (N : Nat)
    (checks : ∀ i < l.length, powers l (1+N*i) = 0) (a : K) :
    sumOver l (fun x => if x^N = a then x else 0) = 0 := by
  apply finite_groups cancel l (fun x => x^N) (fun x => x) _ a
  intro i hi
  rw [progression, checks i hi]

end Jones.PowerSums
