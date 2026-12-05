import Proofs.BarNatanPairingEuler

/-! Paths in the Bar–Natan pairs oriented by their Euler signs. -/

namespace Jones.Khovanov.Reduction

open Pivot

def _root_.Jones.Khovanov.Pivot.QuantumPair.startQuantum (p : QuantumPair) : Int :=
  if p.source.1 % 2 = 0 then p.source.2 else p.target.2

def _root_.Jones.Khovanov.Pivot.QuantumPair.endQuantum (p : QuantumPair) : Int :=
  if p.source.1 % 2 = 0 then p.target.2 else p.source.2

theorem _root_.Jones.Khovanov.Pivot.QuantumPair.weightedContribution_oriented
    (p : QuantumPair) (w : Int → Int) : p.weightedContribution w = w p.startQuantum - w p.endQuantum := by
  by_cases even : p.source.1 % 2 = 0
  · simp [QuantumPair.weightedContribution, paritySign, QuantumPair.startQuantum,
      QuantumPair.endQuantum, even]
  · simp [QuantumPair.weightedContribution, paritySign, QuantumPair.startQuantum,
      QuantumPair.endQuantum, even]
    omega

/-- Reachability by the signed pair orientations, with quantum degree
as the vertex label. Repeated pairs are permitted. -/
inductive PairReach (pairs : List QuantumPair) (root : Int) : Int → Prop where
  | refl : PairReach pairs root root
  | step {p : QuantumPair} (hp : p ∈ pairs) (path : PairReach pairs root p.startQuantum) :
      PairReach pairs root p.endQuantum

private noncomputable def reachableWeight (pairs : List QuantumPair) (root : Int) (q : Int) : Int := by
  classical
  exact if PairReach pairs root q then 1 else 0

private theorem reachableWeight_root (pairs : List QuantumPair) (root : Int) :
    reachableWeight pairs root root = 1 := by
  simp [reachableWeight, PairReach.refl]

private theorem reachableWeight_miss {pairs : List QuantumPair} {root q : Int}
    (miss : ¬PairReach pairs root q) : reachableWeight pairs root q = 0 := by
  simp [reachableWeight,miss]

private theorem weight_nonpositive (pairs : List QuantumPair) (root : Int)
    {p : QuantumPair} (hp : p ∈ pairs) : p.weightedContribution (reachableWeight pairs root) ≤ 0 := by
  rw [p.weightedContribution_oriented]
  by_cases path : PairReach pairs root p.startQuantum
  · have finish := PairReach.step hp path
    simp [reachableWeight,path,finish]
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
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem sum_negative (xs : List α) (f : α → Int) (nonpos : ∀ a ∈ xs, f a ≤ 0)
    (negative : ∃ a ∈ xs, f a < 0) : (xs.map f).sum < 0 := by
  induction xs with
  | nil => obtain ⟨_,mem,_⟩ := negative; exact (List.not_mem_nil mem).elim
  | cons a xs ih =>
    have rest (b) (hb : b ∈ xs) := nonpos b (List.mem_cons_of_mem _ hb)
    have first := nonpos a List.mem_cons_self
    obtain ⟨b,hb,below⟩ := negative
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hb with rfl | inTail
    · have h := sum_nonpositive xs f rest
      omega
    · have h := ih rest ⟨b,inTail,below⟩
      omega

/-- The sink of a weighted balance is reachable from its source. -/
theorem PairReach.of_weighted_balance (pairs : List QuantumPair) (source sink : Int)
    (balance : ∀ w : Int → Int, (pairs.map fun p => p.weightedContribution w).sum =
      w source - w sink) : PairReach pairs source sink := by
  apply Classical.byContradiction
  intro miss
  let w := reachableWeight pairs source
  have eq := balance w
  have nonpos := sum_nonpositive pairs (fun p => p.weightedContribution w)
    (fun p hp => weight_nonpositive pairs source hp)
  rw [show w source = 1 from reachableWeight_root pairs source,
    show w sink = 0 from reachableWeight_miss miss] at eq
  omega

/-- A degree pairing of a unit-Jones knot has a directed quantum path
from zero to its survivor's quantum degree. -/
theorem unitJones_pairing_path_to_survivor (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) :
    PairReach pairs 0 survivor :=
  PairReach.of_weighted_balance pairs 0 survivor (unitJones_pairing_weighted_balance b unit shape)

/-- With survivor zero, each oriented pair has a return path. -/
theorem unitJones_pairing_cycles_at_zero (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,0) :: pairs.flatMap QuantumPair.degrees))
    {p : QuantumPair} (hp : p ∈ pairs) : PairReach pairs p.endQuantum p.startQuantum := by
  apply Classical.byContradiction
  intro miss
  let w := reachableWeight pairs p.endQuantum
  have negative : p.weightedContribution w < 0 := by
    rw [p.weightedContribution_oriented, show w p.startQuantum = 0 from reachableWeight_miss miss,
      show w p.endQuantum = 1 from reachableWeight_root pairs p.endQuantum]
    decide
  have sumNegative := sum_negative pairs (fun r => r.weightedContribution w)
    (fun r hr => weight_nonpositive pairs p.endQuantum hr) ⟨p,hp,negative⟩
  have eq := unitJones_pairing_weighted_balance b unit shape w
  omega

private theorem reach_monotone {pairs : List QuantumPair} (w : Int → Int)
    (step : ∀ p ∈ pairs, w p.startQuantum ≤ w p.endQuantum)
    {a b : Int} (path : PairReach pairs a b) : w a ≤ w b := by
  induction path with
  | refl => exact Int.le_refl _
  | step hp _ ih => exact Int.le_trans ih (step _ hp)

/-- Survivor zero and uniform parity of the sources force ordinary
reduced rank one for a unit-Jones knot. -/
theorem unitJones_rank_one_at_zero_of_uniform_pairs (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,0) :: pairs.flatMap QuantumPair.degrees))
    (parity : Int) (uniform : ∀ p ∈ pairs, p.source.1 % 2 = parity) :
    (homologyDegrees b).length = 1 := by
  let w (q : Int) := if parity = 0 then q else -q
  have rise (p : QuantumPair) (hp : p ∈ pairs) : w p.startQuantum < w p.endQuantum := by
    have gap := p.quantumRise
    by_cases even : parity = 0
    · simpa [w, QuantumPair.startQuantum, QuantumPair.endQuantum, uniform p hp, even] using
        (show p.source.2 < p.target.2 by omega)
    · simpa [w, QuantumPair.startQuantum, QuantumPair.endQuantum, uniform p hp, even] using
        (show -p.target.2 < -p.source.2 by omega)
  have empty : pairs = [] := by
    apply Classical.byContradiction
    intro nonempty
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ nonempty
    have reverse := unitJones_pairing_cycles_at_zero b unit shape hp
    have order := reach_monotone w (fun p hp => Int.le_of_lt (rise p hp)) reverse
    have strict := rise p hp
    omega
  simpa [empty] using shape.length_eq

#print axioms unitJones_pairing_path_to_survivor
#print axioms unitJones_pairing_cycles_at_zero
#print axioms unitJones_rank_one_at_zero_of_uniform_pairs

end Jones.Khovanov.Reduction
