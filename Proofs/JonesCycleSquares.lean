import Init.Grind

/-!
# Laurent degrees for squares around a cycle

See notes/jones-cycle-squares.md. We check local score bounds,
the possible favorable changes at the next degree and the arithmetic
comparing the two orientations. The transfer and the passage from
one vertex to the cyclic sum are paper arguments.
-/

namespace Jones.CycleSquares

inductive State where
  | empty | left | right | both
open State

def weight (n p q : Int) : State → Int
  | empty => 0
  | left => n+p
  | right => n+q
  | both => p+q+max n 0

def bonus (n : Int) : State → Int
  | empty => 0
  | left | right => 1
  | both => if 0 < n then 2 else 1

/-- x,y are the incoming bits at the two ends. -/
def pairs (x y : Int) : State → Int
  | empty => 0
  | left => x
  | right => y
  | both => x+y

def score (n p q x y : Int) (s : State) : Int :=
  2*weight n p q s + bonus n s - pairs x y s

def wins (n p q : Int) (s : State) : Prop :=
  0 ≤ weight n p q s ∧ n+p ≤ weight n p q s ∧
  n+q ≤ weight n p q s ∧ p+q+max n 0 ≤ weight n p q s

def clear (n p q : Int) : Prop :=
  n+p < 0 ∧ n+q < 0 ∧ p+q+max n 0 < 0 ∨
  0 < n+p ∨ 0 < n+q ∨ 0 < p+q+max n 0

def tie (a b c : Int) : Prop :=
  0 < a ∧ b < 0 ∧ c < 0 ∧ a = min (-b) (-c)

theorem exceptional (n p q : Int) (_hn : n ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0) :
    ¬ clear n p q ↔ tie n p q ∨ tie p n q ∨ tie q n p := by
  simp only [tie, clear]
  omega

theorem sameBonus (n p q : Int) (hp : p ≠ 0) (hq : q ≠ 0)
    (ht : clear n p q) (s t : State)
    (hs : wins n p q s) (ht' : wins n p q t) :
    bonus n s = bonus n t := by
  cases s <;> cases t <;> simp only [wins, weight, clear, bonus] at * <;> omega

theorem improve (n p q x y : Int) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ht : clear n p q) (s t : State)
    (hs : wins n p q s) (lt : weight n p q t < weight n p q s) :
    score n p q x y t < score n p q x y s := by
  cases s <;> cases t <;>
    simp only [score, wins, weight, clear, bonus, pairs] at * <;> omega

/-- A replacement one degree below the maximum with the same sign. -/
def gain (n p q x y : Int) (s t : State) : Int :=
  if score n p q x y t + 1 = score n p q x y s ∧
     pairs x y t % 2 = pairs x y s % 2 then 1 else 0

theorem emptyChanges (n p q x y : Int) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ht : clear n p q) (hs : wins n p q empty) :
    gain n p q x y empty left + gain n p q x y empty right +
    gain n p q x y empty both ≤ 2-x-y := by
  simp only [gain, score, wins, weight, clear, bonus, pairs] at *
  omega

/-- The right singleton is identical by reflection. -/
theorem oneChanges (n p q x y : Int) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (ht : clear n p q) (hs : wins n p q left) :
    1 + gain n p q x y left empty + gain n p q x y left right +
    gain n p q x y left both ≤ 2-y := by
  simp only [gain, score, wins, weight, clear, bonus, pairs] at *
  omega

theorem bothChanges (n p q x y : Int) (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hp : p ≠ 0) (hq : q ≠ 0) (ht : clear n p q)
    (hs : wins n p q both) (best : score n p q x y left ≤ score n p q x y both)
    (other : score n p q x y right ≤ score n p q x y both) :
    (if n = -1 then 2 else 1) + gain n p q x y both empty +
    gain n p q x y both left + gain n p q x y both right ≤ 2 := by
  simp only [gain, score, wins, weight, clear, bonus, pairs] at *
  omega

theorem width (n p q : Int) (_hp : p ≠ 0) (hq : q ≠ 0) (s t : State)
    (hs : wins n p q s) (ht : wins (-n) (-p) (-q) t) :
    (weight n p q s - weight n p q both) +
    (weight (-n) (-p) (-q) t - weight (-n) (-p) (-q) both) ≥ 1 := by
  simp only [wins, weight] at *
  omega

theorem twoEnds (r high low a b u v : Int) (size : 4 ≤ r)
    (width : r ≤ u+v) (first : 2*u ≤ high-a+r/2+1)
    (second : 2*v ≤ low-b+r/2+1) : a < high ∨ b < low := by omega

theorem active (r k b e f : Int) (bits : 0 < 2*e+f) (pairs : 0 ≤ e)
    (free : 0 ≤ f) (one : 2*e+f = 1 → b = 1)
    (degree : 2*k+b-e = r) (even : r%2 = 0)
    (sign : e%2 = 0) : 2 ≤ e+f := by omega

theorem shortfall (r e f trace extra : Int) (gap : 2 ≤ e+f)
    (bound : trace ≤ 2*r-e-f) (rest : extra ≤ 1) :
    trace+extra < 2*r := by omega

section Runs

open Lean.Grind
attribute [local instance] Lean.Grind.Semiring.natCast
variable {K : Type} [CommRing K]

/-- Action of W T / D at a double tie. -/
def step (h x : K) (z : K × K) : K × K :=
  (z.1+h*(1-x)*z.2, x*z.2)

theorem compose (h x y : K) (z : K × K) :
    step h x (step h y z) = step h (x*y) z := by
  apply Prod.ext <;> simp only [step] <;> grind

theorem edge (h x : K) :
    step h x (1, 1) = (1+h*(1-x), x) ∧ step h x (h, -1) = (h*x, -x) := by
  constructor <;> apply Prod.ext <;> simp only [step] <;> grind

theorem shortRun (r k h : Int) (len : 0 ≤ k)
    (score : 2*k ≤ h ∧ (k = 0 → h = 0)) :
    r-1+h ≠ r := by omega

theorem margin (r m e f low : Int) (active : 1 ≤ e+f)
    (removed : 1 ≤ m) (bound : low ≤ 2*(r-m)-e-f+m) :
    low ≤ 2*r-2 := by omega

end Runs

end Jones.CycleSquares
