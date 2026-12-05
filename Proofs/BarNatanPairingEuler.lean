import Proofs.BarNatanHomologyPairing
import Proofs.KhovanovWeightedEuler

/-!
# Euler balance for the Bar–Natan pairs

At a quantum cutoff, each pair contributes its homological sign when
its lower endpoint is at or below the cutoff and its higher endpoint
lies above it. For unit Jones, this signed crossing count equals the
difference of the indicators for degree zero and the survivor's degree.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot

def RisingPair.weightedContribution (p : RisingPair) (weight : Int → Int) : Int :=
  paritySign p.source.1 * (weight p.source.2 - weight p.target.2)

theorem RisingPair.weightedEuler_degrees (p : RisingPair) (w : Int → Int) :
    weightedEuler p.degrees w = p.weightedContribution w := by
  simp only [weightedEuler, RisingPair.degrees, RisingPair.weightedContribution,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
    p.homological, paritySign_add_one, Int.neg_mul, Int.mul_sub]
  omega

private theorem weightedEuler_pairs (pairs : List RisingPair) (w : Int → Int) :
    weightedEuler (pairs.flatMap RisingPair.degrees) w =
      (pairs.map fun p => p.weightedContribution w).sum := by
  induction pairs with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, weightedEuler_append,
      p.weightedEuler_degrees, ih]

/-- Against every quantum weight, the signed pair contributions
account for the difference between degree zero and the survivor. -/
theorem unitJones_pairing_weighted_balance (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ survivor : Int × Int, survivor.1 % 2 = 0 ∧
      (∀ cut, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cut
        (BarNatanFiltered.classOfCoefficient b true) ↔ cut ≤ survivor.2) ∧
      ∀ w : Int → Int, ((braidPairing b).pairs.map fun p => p.weightedContribution w).sum =
        w 0 - w survivor.2 := by
  obtain ⟨survivor, perm, filtered⟩ := homologyDegrees_pairing_filtered b knot
  have unitEuler : rankEulerCoefficient (homologyDegrees b) = oneCoefficient :=
    (funext (homology_euler b)).trans ((jonesCoefficient_eq_one_iff b).mp unit)
  have withSurvivor (w : Int → Int) :
      ((braidPairing b).pairs.map fun p => p.weightedContribution w).sum +
        paritySign survivor.1 * w survivor.2 = w 0 := by
    have eq := (weightedEuler_perm perm w).symm.trans (weightedEuler_unit (homologyDegrees b) unitEuler w)
    rw [weightedEuler_append, weightedEuler_pairs] at eq
    simpa [weightedEuler] using eq
  have constant (pairs : List RisingPair) :
      (pairs.map fun p => p.weightedContribution (fun _ => 1)).sum = 0 := by
    induction pairs with
    | nil => rfl
    | cons p rest ih =>
      change p.weightedContribution (fun _ => 1) + (rest.map fun p => p.weightedContribution (fun _ => 1)).sum = 0
      rw [ih]
      simp [RisingPair.weightedContribution]
  have sign : paritySign survivor.1 = 1 := by
    simpa [constant] using withSurvivor (fun _ => 1)
  have even : survivor.1 % 2 = 0 := by
    unfold paritySign at sign
    split at sign
    · assumption
    · contradiction
  refine ⟨survivor, even, filtered, fun w => ?_⟩
  have eq := withSurvivor w
  rw [sign, Int.one_mul] at eq
  omega

/-- Signed contribution of a single pivot crossing a quantum cutoff. -/
def RisingPair.cutContribution (p : RisingPair) (cut : Int) : Int :=
  if p.source.2 ≤ cut ∧ cut < p.target.2 then paritySign p.source.1 else 0

theorem RisingPair.weightedContribution_cutoff (p : RisingPair) (cut : Int) :
    p.weightedContribution (fun q => if q ≤ cut then 1 else 0) = p.cutContribution cut := by
  have rise := p.quantum
  by_cases low : p.source.2 ≤ cut
  · by_cases high : p.target.2 ≤ cut
    · have stopped : ¬cut < p.target.2 := by omega
      simp [weightedContribution, cutContribution, low, high, stopped]
    · have beforeTarget : cut < p.target.2 := by omega
      simp [weightedContribution, cutContribution, low, high, beforeTarget]
  · have high : ¬p.target.2 ≤ cut := by omega
    simp [weightedContribution, cutContribution, low, high]

/-- For unit Jones, the signed crossing count is the difference of the
degree-zero and survivor indicators at every quantum cutoff. -/
theorem unitJones_pairing_cutoffs (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ survivor : Int × Int,
      (∀ cut, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cut
        (BarNatanFiltered.classOfCoefficient b true) ↔ cut ≤ survivor.2) ∧
      ∀ cut : Int, ((braidPairing b).pairs.map fun p => p.cutContribution cut).sum =
        (if 0 ≤ cut then 1 else 0) - (if survivor.2 ≤ cut then 1 else 0) := by
  obtain ⟨survivor, _, filtered, balance⟩ := unitJones_pairing_weighted_balance b knot unit
  refine ⟨survivor, filtered, fun cut => ?_⟩
  simpa only [RisingPair.weightedContribution_cutoff] using balance (fun q => if q ≤ cut then 1 else 0)

/-- The survivor's quantum degree is the sum of the signed quantum
gaps of all recorded pairs when Jones is identically one. -/
theorem unitJones_pairing_moment (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ survivor : Int × Int,
      (∀ cut, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cut
        (BarNatanFiltered.classOfCoefficient b true) ↔ cut ≤ survivor.2) ∧
      survivor.2 = ((braidPairing b).pairs.map fun p => paritySign p.source.1 * p.gap).sum := by
  obtain ⟨survivor, _, filtered, balance⟩ := unitJones_pairing_weighted_balance b knot unit
  have signFlip (p : RisingPair) : p.weightedContribution id = -(paritySign p.source.1 * p.gap) := by
    simp only [RisingPair.weightedContribution, RisingPair.gap, id, Int.mul_sub]
    omega
  have pairsNeg (pairs : List RisingPair) : (pairs.map fun p => p.weightedContribution id).sum =
      -(pairs.map fun p => paritySign p.source.1 * p.gap).sum := by
    induction pairs with
    | nil => rfl
    | cons p tail ih =>
      change p.weightedContribution id + (tail.map fun p => p.weightedContribution id).sum =
        -(paritySign p.source.1 * p.gap + (tail.map fun p => paritySign p.source.1 * p.gap).sum)
      rw [ih, signFlip]
      omega
  have eq := balance id
  rw [pairsNeg] at eq
  change _ = 0 - survivor.2 at eq
  exact ⟨survivor, filtered, by omega⟩

private theorem paritySign_nonzero (h : Int) : paritySign h ≠ 0 := by
  unfold paritySign
  split <;> decide

private theorem active_of_balanced (p r : RisingPair) (cut : Int)
    (balance : p.cutContribution cut + r.cutContribution cut = 0)
    (active : p.source.2 ≤ cut ∧ cut < p.target.2) : r.source.2 ≤ cut ∧ cut < r.target.2 := by
  apply Classical.byContradiction
  intro inactive
  have impossible : paritySign p.source.1 = 0 := by
    simpa [RisingPair.cutContribution, active, inactive] using balance
  exact paritySign_nonzero p.source.1 impossible

/-- Two balanced pairs have identical quantum intervals and opposite
homological parities at their sources. -/
theorem balanced_two_pairs (p r : RisingPair) (balance : ∀ cut, p.cutContribution cut + r.cutContribution cut = 0) :
    p.source.2 = r.source.2 ∧ p.target.2 = r.target.2 ∧ p.source.1 % 2 ≠ r.source.1 % 2 := by
  have riseP := p.quantum
  have riseR := r.quantum
  have reverse (cut) : r.cutContribution cut + p.cutContribution cut = 0 := by
    rw [Int.add_comm, balance cut]
  have rAtP := active_of_balanced p r p.source.2 (balance _) ⟨Int.le_refl _, by omega⟩
  have pAtR := active_of_balanced r p r.source.2 (reverse _) ⟨Int.le_refl _, by omega⟩
  have sameStart : p.source.2 = r.source.2 := by omega
  have noShorterP : ¬p.target.2 < r.target.2 := by
    intro shorter
    have pAtEnd := active_of_balanced r p p.target.2 (reverse _) ⟨by omega, shorter⟩
    omega
  have noShorterR : ¬r.target.2 < p.target.2 := by
    intro shorter
    have rAtEnd := active_of_balanced p r r.target.2 (balance _) ⟨by omega, shorter⟩
    omega
  have cancel : paritySign p.source.1 + paritySign r.source.1 = 0 := by
    have pActive : p.source.2 ≤ p.source.2 ∧ p.source.2 < p.target.2 := ⟨Int.le_refl _, by omega⟩
    simpa only [RisingPair.cutContribution, ite_eq_left pActive, ite_eq_left rAtP] using balance p.source.2
  refine ⟨sameStart, by omega, ?_⟩
  intro sameParity
  unfold paritySign at cancel
  rw [sameParity] at cancel
  split at cancel <;> omega

private theorem list_of_length_two {xs : List α} (size : xs.length = 2) :
    ∃ a b, xs = [a,b] := by
  cases xs with
  | nil => simp at size
  | cons a rest =>
    cases rest with
    | nil => simp at size
    | cons b tail =>
      have hlen : tail.length = 0 := by
        simp only [List.length_cons] at size
        omega
      have empty : tail = [] := List.length_eq_zero_iff.mp hlen
      exact ⟨a, b, by rw [empty]⟩

/-- Unit Jones, ordinary rank five, and canonical cutoff zero force
the two recorded pivots to span the same quantum interval with
opposite source homological parities. -/
theorem same_interval_of_unitJones_rank_five_at_zero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (atZero : (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 0
      (BarNatanFiltered.classOfCoefficient b true))
    (notAbove : ¬(BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) 1
      (BarNatanFiltered.classOfCoefficient b true)) :
    ∃ p r : RisingPair, (braidPairing b).pairs = [p,r] ∧ p.source.2 = r.source.2 ∧
      p.target.2 = r.target.2 ∧ p.source.1 % 2 ≠ r.source.1 % 2 := by
  have size := homologyDegrees_length_eq_pairs b knot
  obtain ⟨p,r, pairs⟩ := list_of_length_two (xs := (braidPairing b).pairs) (by omega)
  obtain ⟨survivor, filtered, balance⟩ := unitJones_pairing_cutoffs b knot unit
  have zero : survivor.2 = 0 := by
    have lower := (filtered 0).mp atZero
    have upper : ¬1 ≤ survivor.2 := fun h => notAbove ((filtered 1).mpr h)
    omega
  refine ⟨p, r, pairs, balanced_two_pairs p r ?_⟩
  intro cut
  simpa [pairs, zero] using balance cut

end Jones.Khovanov.Reduction
