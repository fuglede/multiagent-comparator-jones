import Init.Grind

/-!
# Laurent orders for a single negative crossing class

See notes/jones-one-negative-class.md. This file checks the alternating
sums and order estimates. The Seifert graph and gap arguments are on paper.
-/

namespace Jones.OneNegativeClass

/-- Sum over all subsets with sign (-1)^size, evaluating f at the
size of the subset. Split according to the last element. -/
def alt (f : Nat → Int) : Nat → Int
  | 0 => f 0
  | n+1 => alt f n - alt (fun j => f (j+1)) n

theorem constant (c : Int) (n : Nat) :
    alt (fun _ => c) (n+1) = 0 := by
  rw [alt, Int.sub_self]

/-- Every positive number of available sites gives leading mass one
after the sign change for a nonempty selection. -/
theorem leadingMass (n : Nat) :
    alt (fun j => if j = 0 then 0 else -1) (n+1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alt, ih]
    simp only [Nat.succ_ne_zero, ↓reduceIte, constant, Int.sub_zero]

/-- An empty selection and a singleton contribute nothing for an
outside bundle. The other selections give one less than its size. -/
theorem outsideMass (n : Nat) :
    alt (fun j => if 2 ≤ j then 1 else 0) (n+1) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alt, ih]
    have aux (k : Nat) :
        alt (fun j => if 2 ≤ j+1 then 1 else 0) (k+1) = -1 := by
      induction k with
      | zero => rfl
      | succ k prev =>
        rw [alt, prev]
        have e : (fun j : Nat => if 2 ≤ j+1+1 then (1 : Int) else 0) =
                 (fun _ => (1 : Int)) := by
          funext j
          rw [ite_eq_left (by omega)]
        rw [e, constant, Int.sub_zero]
    rw [aux]; omega

/-- In 2h-s the local correction for j ≥ 2 is 2(j-1)-j = j-2,
and the sign for a step is (-1)^(j-1), so alt uses 2-j. -/
def step (j : Nat) : Int := if 2 ≤ j then 2-(j : Int) else 0

private theorem affine (c : Int) (n : Nat) :
    alt (fun j => c-(j : Int)) (n+2) = 0 := by
  induction n generalizing c with
  | zero => simp [alt]; omega
  | succ n ih =>
    rw [alt, ih]
    have e : (fun j : Nat => c - ((j+1 : Nat) : Int)) =
             (fun j : Nat => (c-1) - (j : Int)) := by
      funext j
      omega
    rw [e, ih, Int.sub_zero]

private theorem shiftedStep (n : Nat) :
    alt (fun j => step (j+1)) (n+2) = -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [alt, ih]
    have e : (fun j : Nat => step (j+1+1)) =
             (fun j : Nat => 0-(j : Int)) := by
      funext j
      rw [step, ite_eq_left (by omega)]
      omega
    rw [e, affine, Int.sub_zero]

theorem stepMass (n : Nat) : alt step (n+2) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [alt, ih, shiftedStep]; omega

/-- A connecting path has rank at least k. Extra rank and a
nonzero restricted form each cost at least one order. -/
theorem order (g b k size r f deg : Int)
    (connected : k ≤ r) (nonneg : 0 ≤ f)
    (bound : deg ≤ size+1-r-f) :
    g-1+k-b ≤ g+size-b-deg ∧
    (g+size-b-deg = g-1+k-b → r = k ∧ f = 0) ∧
    (r = k+1 → g+size-b-deg ≤ g+k-b → f = 0) := by omega

theorem parity (k b g chosen : Int) (evenCycle : (b+k) % 2 = 0) :
    (chosen-b) % 2 = (chosen-k) % 2 ∧
    (g-1+k-b = 0 → g % 2 = 1) := by omega

/-- P and Q count excess edges in step and outside bundles. -/
theorem second (g mu P Q a gain loss : Int)
    (rank : 2*g = 1+mu+P+Q) :
    1-2*g+P-a + (Q+gain-loss) = -mu-a+gain-loss ∧
    -2*g+P+Q = -(1+mu) := by omega

theorem necessary (mu a gain loss g b k : Int)
    (cyclic : 0 ≤ mu) (positive : 0 < mu+a) (nonneg : 0 ≤ loss)
    (split : 0 < gain → 2 ≤ a) (steps : a ≤ k)
    (lead : g-1+k-b = 0) (next : -mu-a+gain-loss = 0) :
    2 ≤ gain ∧ 2 ≤ k ∧ g+1 ≤ b := by omega

end Jones.OneNegativeClass
