import Init.Grind

/-!
# Arithmetic for the two lowest Laurent orders

See notes/jones-signed-flats.md. Support, the description of the
coefficient by restrictions, and the independence of circuit blocks
are proved on paper.
-/

namespace Jones.SignedFlats

/-- Deleting any number of negative labels loses a degree before
the positive additions. With no deletion, only a single short
addition raising the degree can contribute at relative order one. -/
theorem firstOrders (old new cost added : Int)
    (num : 0 ≤ added) (expense : 2*added ≤ cost)
    (growth : new ≤ old+added) (near : cost+old-new ≤ 1) :
    added ≤ 1 ∧ (added = 1 → cost = 2 ∧ new = old+1) ∧
    ¬ (2*added+1 ≤ cost ∧ new ≤ old-1+added) := by
  omega

/-- Equality in the bound on the second coefficient forces the
entire negative cycle space into the radical. -/
theorem equalityCase (g h s b c : Int)
    (span : h ≤ s) (rad : b ≤ h) (dirs : c ≤ 2*g-2*h+b)
    (second : c-2*(g-h)-s = 0) :
    s = h ∧ b = h ∧ c = 2*g-h := by
  omega

/-- Each restriction class contains two odd lengths, both at least
three in absolute value if unit lengths are excluded. -/
theorem genusBounds (g h oddSum : Int)
    (first : oddSum ≤ g-h) (pairs : 2*h ≤ oddSum) :
    3*h ≤ g ∧ (6*h ≤ oddSum → 7*h ≤ g) := by
  omega

/-- A proper circuit flat omitting j edges of total m has this
cost difference from the full flat. -/
theorem circuitDifference (size j m : Int) :
    (size-j+m) - (size-1) = 1+(m-j) := by omega

/-- At least two negatives give an advantage of at least three over
the full flat. Removing a negative from this omission set costs
two or more. At most one short positive can be added. -/
theorem severalNegative (n total drop add cost : Int)
    (many : 2 ≤ n) (lengths : total ≤ -n)
    (del : 0 ≤ drop) (ins : 0 ≤ add)
    (price : 2*drop+add ≤ cost) (near : cost = 1) :
    1+total-n ≤ -3 ∧ drop = 0 ∧ add ≤ 1 := by omega

/-- The gap to the best pair has odd parity. In the case of a
unique best pair below full, any other pair is at least two more
expensive, and further positives cost at least three each. -/
theorem oneNegative (u b v : Int)
    (least : 2 ≤ u) (parityB : u % 2 = b % 2)
    (larger : u < v) (parityV : u % 2 = v % 2) :
    u-b-1 ≠ 0 ∧ (u-b-1)+2 ≤ v-b-1 ∧ 3 ≤ v-1 := by omega

/-- The three counts per block are the number of near competitors,
the minimizing rank and the number of distinct nonzero restrictions.
The circuit argument yields a bound by the rank alone. -/
structure Counts where
  near : Nat
  rank : Nat
  restrictions : Nat
  bound : near ≤ rank

def total (f : Counts → Nat) : List Counts → Nat
  | [] => 0
  | x :: xs => f x + total f xs

theorem nearBound (blocks : List Counts) :
    total Counts.near blocks ≤ total Counts.rank blocks := by
  induction blocks with
  | nil => exact Nat.le_refl _
  | cons b bs ih => exact Nat.add_le_add b.bound ih

/-- A proper minimizer has a nonzero restriction. The bound summed
over the blocks then forces a strictly negative second coefficient. -/
theorem nextNegative (blocks : List Counts) (c : Nat)
    (proper : 0 < total Counts.restrictions blocks)
    (directions : c ≤ total Counts.rank blocks) :
    (total Counts.near blocks : Int) + c - 2*(total Counts.rank blocks : Int)
       - (total Counts.restrictions blocks : Int) < 0 := by
  have bound := nearBound blocks
  omega

end Jones.SignedFlats
