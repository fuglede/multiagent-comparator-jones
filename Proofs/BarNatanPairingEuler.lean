import Proofs.BarNatanDegreePairing
import Proofs.KhovanovWeightedEuler

/-! Euler balance for the certified Bar–Natan pairs. -/

namespace Jones.Khovanov.Reduction

open Pivot

def _root_.Jones.Khovanov.Pivot.QuantumPair.weightedContribution (p : QuantumPair)
    (weight : Int → Int) : Int :=
  paritySign p.source.1 * (weight p.source.2 - weight p.target.2)

private theorem paritySign_succ (i : Int) : paritySign (i+1) = -paritySign i := by
  unfold paritySign
  split <;> split <;> omega

private theorem weightedEuler_pair (p : QuantumPair) (w : Int → Int) :
    weightedEuler p.degrees w = p.weightedContribution w := by
  simp [weightedEuler, QuantumPair.degrees, QuantumPair.weightedContribution,
    p.adjacent, paritySign_succ, Int.neg_mul, Int.mul_sub]
  omega

private theorem weightedEuler_pairs (pairs : List QuantumPair) (w : Int → Int) :
    weightedEuler (pairs.flatMap QuantumPair.degrees) w =
      (pairs.map fun p => p.weightedContribution w).sum := by
  induction pairs with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, weightedEuler_append,
      weightedEuler_pair, ih]

/-- Against every quantum weight, the signed pair contributions
account for the difference between degree zero and the survivor. -/
theorem unitJones_pairing_weighted_balance (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (weight : Int → Int) :
    (pairs.map fun p => p.weightedContribution weight).sum = weight 0 - weight survivor := by
  have unitEuler : rankEulerCoefficient (homologyDegrees b) = oneCoefficient :=
    (funext (homology_euler b)).trans ((jonesCoefficient_eq_one_iff b).mp unit)
  have balance := (weightedEuler_perm shape weight).symm.trans
    (weightedEuler_unit (homologyDegrees b) unitEuler weight)
  change paritySign 0 * weight survivor + weightedEuler (pairs.flatMap QuantumPair.degrees) weight =
    weight 0 at balance
  rw [weightedEuler_pairs] at balance
  simp [paritySign] at balance
  omega

/-- Signed contribution of a single pivot crossing a quantum cutoff. -/
def _root_.Jones.Khovanov.Pivot.QuantumPair.cutContribution (p : QuantumPair) (cut : Int) : Int :=
  if p.source.2 ≤ cut ∧ cut < p.target.2 then paritySign p.source.1 else 0

private theorem weightedContribution_cutoff (p : QuantumPair) (cut : Int) :
    p.weightedContribution (fun q => if q ≤ cut then 1 else 0) = p.cutContribution cut := by
  have rise := p.quantumRise
  by_cases low : p.source.2 ≤ cut
  · by_cases high : p.target.2 ≤ cut
    · have stopped : ¬cut < p.target.2 := by omega
      simp [QuantumPair.weightedContribution, QuantumPair.cutContribution, low, high, stopped]
    · have beforeTarget : cut < p.target.2 := by omega
      simp [QuantumPair.weightedContribution, QuantumPair.cutContribution, low, high, beforeTarget]
  · have high : ¬p.target.2 ≤ cut := by omega
    simp [QuantumPair.weightedContribution, QuantumPair.cutContribution, low, high]

/-- For unit Jones, the signed crossing count is the difference of the
degree-zero and survivor indicators at every quantum cutoff. -/
theorem unitJones_pairing_cutoffs (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (cut : Int) :
    (pairs.map fun p => p.cutContribution cut).sum =
      (if 0 ≤ cut then 1 else 0) - (if survivor ≤ cut then 1 else 0) := by
  simpa only [weightedContribution_cutoff] using
    unitJones_pairing_weighted_balance b unit shape (fun q => if q ≤ cut then 1 else 0)

/-- The survivor's quantum degree is the sum of the signed quantum
increases when Jones is identically one. -/
theorem unitJones_pairing_moment (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) :
    survivor = (pairs.map fun p => paritySign p.source.1 * (p.target.2 - p.source.2)).sum := by
  have signFlip (p : QuantumPair) :
      p.weightedContribution id = -(paritySign p.source.1 * (p.target.2 - p.source.2)) := by
    simp only [QuantumPair.weightedContribution, id, Int.mul_sub]
    omega
  have pairsNeg (pairs : List QuantumPair) : (pairs.map fun p => p.weightedContribution id).sum =
      -(pairs.map fun p => paritySign p.source.1 * (p.target.2 - p.source.2)).sum := by
    induction pairs with
    | nil => rfl
    | cons p tail ih =>
      change p.weightedContribution id + (tail.map fun p => p.weightedContribution id).sum =
        -(paritySign p.source.1 * (p.target.2 - p.source.2) +
          (tail.map fun p => paritySign p.source.1 * (p.target.2-p.source.2)).sum)
      rw [ih,signFlip]
      omega
  have eq := unitJones_pairing_weighted_balance b unit shape id
  rw [pairsNeg] at eq
  change _ = 0 - survivor at eq
  omega

private theorem active_of_balanced (p r : QuantumPair) (cut : Int)
    (balance : p.cutContribution cut + r.cutContribution cut = 0)
    (active : p.source.2 ≤ cut ∧ cut < p.target.2) : r.source.2 ≤ cut ∧ cut < r.target.2 := by
  by_cases other : r.source.2 ≤ cut ∧ cut < r.target.2
  · exact other
  · simp [QuantumPair.cutContribution,active,other,paritySign] at balance
    split at balance <;> contradiction

/-- Two balanced pairs have identical quantum intervals and opposite
homological parities at their sources. -/
theorem balanced_two_pairs (p r : QuantumPair)
    (balance : ∀ cut, p.cutContribution cut + r.cutContribution cut = 0) :
    p.source.2 = r.source.2 ∧ p.target.2 = r.target.2 ∧ p.source.1 % 2 ≠ r.source.1 % 2 := by
  have riseP := p.quantumRise
  have riseR := r.quantumRise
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
    simpa [QuantumPair.cutContribution,pActive,rAtP] using balance p.source.2
  refine ⟨sameStart, by omega, ?_⟩
  intro sameParity
  unfold paritySign at cancel
  rw [sameParity] at cancel
  split at cancel <;> omega

private theorem pair_degrees_length (pairs : List QuantumPair) :
    (pairs.flatMap QuantumPair.degrees).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p tail ih => simp [QuantumPair.degrees,ih]; omega

/-- At rank five and canonical level zero, the two pairs have identical
quantum intervals and opposite source homological parities. -/
theorem same_interval_of_unitJones_rank_five_at_zero (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (atZero : canonicalClassAbove b 0) (notAbove : ¬ canonicalClassAbove b 1) :
    ∃ p r : QuantumPair, (homologyDegrees b).Perm
        ((0,0) :: [p,r].flatMap QuantumPair.degrees) ∧
      p.source.2 = r.source.2 ∧ p.target.2 = r.target.2 ∧ p.source.1 % 2 ≠ r.source.1 % 2 := by
  obtain ⟨survivor,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  have lower := (filtration 0).mp atZero
  have upper : ¬1 ≤ survivor := fun h => notAbove ((filtration 1).mpr h)
  have zero : survivor = 0 := by omega
  subst survivor
  have size := shape.length_eq
  rw [rank,List.length_cons,pair_degrees_length] at size
  let length : pairs.length = 2 := by omega
  let p := pairs[0]'(length ▸ by decide)
  let r := pairs[1]'(length ▸ by decide)
  have exactPairs : pairs = [p,r] := List.eq_getElem_of_length_eq_two pairs length
  rw [exactPairs] at shape
  refine ⟨p,r,shape,balanced_two_pairs p r ?_⟩
  intro cut
  simpa [Int.sub_self] using unitJones_pairing_cutoffs b unit shape cut

#print axioms unitJones_pairing_weighted_balance
#print axioms unitJones_pairing_cutoffs
#print axioms unitJones_pairing_moment
#print axioms same_interval_of_unitJones_rank_five_at_zero

end Jones.Khovanov.Reduction
