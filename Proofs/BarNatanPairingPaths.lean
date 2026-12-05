import Proofs.BarNatanPairingEuler

/-!
# Directed paths in the signed Bar–Natan pairs

Orient an even-source pair toward higher quantum degree and an
odd-source pair toward lower quantum degree. The weighted unit-Jones
identity is the signed outgoing degree minus incoming degree identity
for this finite list of directed edges.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot

def RisingPair.startQuantum (p : RisingPair) : Int :=
  if p.source.1 % 2 = 0 then p.source.2 else p.target.2

def RisingPair.endQuantum (p : RisingPair) : Int :=
  if p.source.1 % 2 = 0 then p.target.2 else p.source.2

theorem RisingPair.weightedContribution_oriented (p : RisingPair) (w : Int → Int) :
    p.weightedContribution w = w p.startQuantum - w p.endQuantum := by
  by_cases even : p.source.1 % 2 = 0
  · simp [RisingPair.weightedContribution, paritySign, RisingPair.startQuantum, RisingPair.endQuantum, even]
  · simp [RisingPair.weightedContribution, paritySign, RisingPair.startQuantum, RisingPair.endQuantum, even]
    omega

/-- Reachability by the signed pair orientations, with quantum degree
as the vertex label. Repeated pairs are permitted. -/
inductive PairReach (pairs : List RisingPair) (root : Int) : Int → Prop where
  | refl : PairReach pairs root root
  | step {p : RisingPair} (hp : p ∈ pairs) (path : PairReach pairs root p.startQuantum) :
      PairReach pairs root p.endQuantum

private noncomputable def reachableWeight (pairs : List RisingPair) (root : Int) (q : Int) : Int := by
  classical
  exact if PairReach pairs root q then 1 else 0

private theorem reachableWeight_root (pairs : List RisingPair) (root : Int) :
    reachableWeight pairs root root = 1 := by
  simp [reachableWeight, PairReach.refl]

private theorem reachableWeight_miss {pairs : List RisingPair} {root q : Int} (miss : ¬PairReach pairs root q) :
    reachableWeight pairs root q = 0 := by
  simp [reachableWeight, miss]

private theorem weight_nonpositive (pairs : List RisingPair) (root : Int) {p : RisingPair} (hp : p ∈ pairs) :
    p.weightedContribution (reachableWeight pairs root) ≤ 0 := by
  rw [p.weightedContribution_oriented]
  by_cases path : PairReach pairs root p.startQuantum
  · have finish := PairReach.step hp path
    simp [reachableWeight, path, finish]
  · rw [reachableWeight_miss path]
    unfold reachableWeight
    split <;> decide

private theorem sum_nonpositive (xs : List α) (f : α → Int) (nonpos : ∀ a ∈ xs, f a ≤ 0) :
    (xs.map f).sum ≤ 0 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have first := nonpos a List.mem_cons_self
    have rest := ih (fun a ha => nonpos a (List.mem_cons_of_mem _ ha))
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem sum_negative (xs : List α) (f : α → Int) (nonpos : ∀ a ∈ xs, f a ≤ 0)
    (negative : ∃ a ∈ xs, f a < 0) : (xs.map f).sum < 0 := by
  induction xs with
  | nil => obtain ⟨_, mem, _⟩ := negative; exact (List.not_mem_nil mem).elim
  | cons a xs ih =>
    have nonposTail (b) (hb : b ∈ xs) := nonpos b (List.mem_cons_of_mem _ hb)
    have first := nonpos a List.mem_cons_self
    obtain ⟨b, hb, below⟩ := negative
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | inTail
    · have rest := sum_nonpositive xs f nonposTail
      omega
    · have rest := ih nonposTail ⟨b, inTail, below⟩
      omega

/-- A signed balance with one source and one sink gives a directed path. -/
theorem PairReach.of_weighted_balance (pairs : List RisingPair) (a b : Int)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum = w a - w b) :
    PairReach pairs a b := by
  apply Classical.byContradiction
  intro miss
  let w := reachableWeight pairs a
  have eq := balance w
  have nonpos := sum_nonpositive pairs (fun p => p.weightedContribution w)
    (fun p hp => weight_nonpositive pairs a hp)
  rw [show w a = 1 from reachableWeight_root pairs a,
    show w b = 0 from reachableWeight_miss miss] at eq
  omega

/-- A unit-Jones knot has a directed quantum path from zero to the
filtration degree of the canonical class. -/
theorem unitJones_pairing_path_to_survivor (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ survivor : Int × Int,
      (∀ cut, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cut
        (BarNatanFiltered.classOfCoefficient b true) ↔ cut ≤ survivor.2) ∧
      PairReach (braidPairing b).pairs 0 survivor.2 := by
  obtain ⟨survivor, _, filtered, balance⟩ := unitJones_pairing_weighted_balance b knot unit
  exact ⟨survivor, filtered, PairReach.of_weighted_balance _ 0 survivor.2 balance⟩

/-- If the canonical class has filtration degree zero, every directed
pair lies on a cycle. -/
theorem unitJones_pairing_cycles_at_zero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (atZero : (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 0
      (BarNatanFiltered.classOfCoefficient b true))
    (notAbove : ¬(BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 1
      (BarNatanFiltered.classOfCoefficient b true))
    (p : RisingPair) (hp : p ∈ (braidPairing b).pairs) :
    PairReach (braidPairing b).pairs p.endQuantum p.startQuantum := by
  obtain ⟨survivor, _, filtered, balance⟩ := unitJones_pairing_weighted_balance b knot unit
  have atDegreeZero : survivor.2 = 0 := by
    have lower := (filtered 0).mp atZero
    have upper : ¬1 ≤ survivor.2 := fun h => notAbove ((filtered 1).mpr h)
    omega
  apply Classical.byContradiction
  intro miss
  let pairs := (braidPairing b).pairs
  let w := reachableWeight pairs p.endQuantum
  have negative : p.weightedContribution w < 0 := by
    rw [p.weightedContribution_oriented, show w p.startQuantum = 0 from reachableWeight_miss miss,
      show w p.endQuantum = 1 from reachableWeight_root pairs p.endQuantum]
    decide
  have sumNegative := sum_negative pairs (fun r => r.weightedContribution w)
    (fun r hr => weight_nonpositive pairs p.endQuantum hr) ⟨p, hp, negative⟩
  have eq := balance w
  change (pairs.map fun p => p.weightedContribution w).sum = w 0 - w survivor.2 at eq
  rw [atDegreeZero] at eq
  omega

private theorem reach_monotone {pairs : List RisingPair} (w : Int → Int)
    (step : ∀ p ∈ pairs, w p.startQuantum ≤ w p.endQuantum)
    {a b : Int} (path : PairReach pairs a b) : w a ≤ w b := by
  induction path with
  | refl => exact Int.le_refl _
  | step hp _ ih => exact Int.le_trans ih (step _ hp)

/-- At filtration zero, uniform source parity across the recorded
pivots forces ordinary reduced rank one for a unit-Jones knot. -/
theorem unitJones_rank_one_at_zero_of_uniform_pairs (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (atZero : (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 0
      (BarNatanFiltered.classOfCoefficient b true))
    (notAbove : ¬(BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 1
      (BarNatanFiltered.classOfCoefficient b true))
    (parity : Int) (uniform : ∀ p ∈ (braidPairing b).pairs, p.source.1 % 2 = parity) :
    (homologyDegrees b).length = 1 := by
  let w (q : Int) := if parity = 0 then q else -q
  have rise (p : RisingPair) (hp : p ∈ (braidPairing b).pairs) : w p.startQuantum < w p.endQuantum := by
    have gap := p.quantum
    by_cases even : parity = 0
    · simpa [w, RisingPair.startQuantum, RisingPair.endQuantum, uniform p hp, even] using
        (show p.source.2 < p.target.2 by omega)
    · simpa [w, RisingPair.startQuantum, RisingPair.endQuantum, uniform p hp, even] using
        (show -p.target.2 < -p.source.2 by omega)
  have empty : (braidPairing b).pairs = [] := by
    apply Classical.byContradiction
    intro nonempty
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ nonempty
    have reverse := unitJones_pairing_cycles_at_zero b knot unit atZero notAbove p hp
    have order := reach_monotone w (fun p hp => Int.le_of_lt (rise p hp)) reverse
    have strictly := rise p hp
    omega
  simpa [empty] using homologyDegrees_length_eq_pairs b knot

end Jones.Khovanov.Reduction
