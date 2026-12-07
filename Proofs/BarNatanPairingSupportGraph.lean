import Proofs.BarNatanMarkovFiltration
import Proofs.ClosurePermutation
import Proofs.JonesCoefficientSupport

/-! Directed quantum edges of the Bar–Natan degree pairing. -/

namespace Jones.Khovanov.Reduction

open Pivot

/-- Orient a pair from its positive Euler contribution to its negative one. -/
def pairEdge (p : QuantumPair) : Int × Int :=
  if p.source.1 % 2 = 0 then (p.source.2, p.target.2) else (p.target.2, p.source.2)

/-- An edge that an adjacent, quantum-raising pair in this basis can realize. -/
def pairingEdge (basis : BigradedBasis) (start finish : Int) : Prop :=
  ∃ p : QuantumPair, p.source ∈ basis ∧ p.target ∈ basis ∧ pairEdge p = (start,finish)

/-- Paths using edges supported by the ordinary homology bidegrees. -/
inductive PairingReachable (basis : BigradedBasis) (start : Int) : Int → Prop where
  | refl : PairingReachable basis start start
  | step {u v} : PairingReachable basis start u → pairingEdge basis u v → PairingReachable basis start v

private theorem pairEdges_supported {basis : BigradedBasis} {survivor : Int} {pairs : List QuantumPair}
    (shape : basis.Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (p : QuantumPair) (member : p ∈ pairs) : pairingEdge basis (pairEdge p).1 (pairEdge p).2 := by
  have inBasis {grade : Int × Int} (inPair : grade ∈ p.degrees) : grade ∈ basis :=
    shape.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p,member,inPair⟩))
  exact ⟨p,inBasis (by simp [QuantumPair.degrees]),inBasis (by simp [QuantumPair.degrees]),rfl⟩

private theorem edge_count_balance (pairs : List QuantumPair) (q : Int) :
    ((pairs.map fun p => (pairEdge p).1).count q : Int) -
      ((pairs.map fun p => (pairEdge p).2).count q : Int) =
        (pairs.map fun p => p.eulerContribution q).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.count_cons, List.sum_cons, QuantumPair.eulerContribution,
      paritySign, pairEdge] at *
    by_cases even : p.source.1 % 2 = 0 <;>
      by_cases source : p.source.2 = q <;> by_cases target : p.target.2 = q <;>
      simp [even,source,target] <;> omega

private theorem sum_perm {left right : List Int} (perm : left.Perm right) : left.sum = right.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [Int.add_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem sum_edge_weights (pairs : List QuantumPair) (weight : Int → Int) :
    (pairs.map fun p => weight (pairEdge p).2 - weight (pairEdge p).1).sum =
      ((pairs.map fun p => (pairEdge p).2).map weight).sum -
        ((pairs.map fun p => (pairEdge p).1).map weight).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih => simp only [List.map_cons,List.sum_cons,ih]; omega

/-- Unit Jones conserves any weight on quantum vertices except for the
boundary from quantum zero to the survivor. -/
theorem unit_pairing_weight_balance (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees))
    (weight : Int → Int) :
    (pairs.map fun p => weight (pairEdge p).2 - weight (pairEdge p).1).sum = weight survivor - weight 0 := by
  have same : (survivor :: pairs.map fun p => (pairEdge p).1).Perm
      (0 :: pairs.map fun p => (pairEdge p).2) := by
    apply List.perm_iff_count.mpr
    intro q
    have count := edge_count_balance pairs q
    rw [unit_jones_pairing_balance b unit shape q] at count
    by_cases zero : q = 0
    · subst q
      by_cases atSurvivor : survivor = 0 <;>
        simp [oneCoefficient,atSurvivor] at count ⊢ <;> omega
    · by_cases atSurvivor : survivor = q <;>
        simp [oneCoefficient,zero,Ne.symm zero,atSurvivor] at count ⊢ <;> omega
  have sums := sum_perm (same.map weight)
  simp only [List.map_cons,List.sum_cons] at sums
  rw [sum_edge_weights]
  omega

private theorem sum_change_nonnegative (pairs : List QuantumPair) (weight : Int → Int)
    (monotone : ∀ p ∈ pairs, weight (pairEdge p).1 ≤ weight (pairEdge p).2) :
    0 ≤ (pairs.map fun p => weight (pairEdge p).2 - weight (pairEdge p).1).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    have head := monotone p (by simp)
    have tail := ih (fun q h => monotone q (List.mem_cons_of_mem _ h))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem change_le_sum (pairs : List QuantumPair) (weight : Int → Int)
    (monotone : ∀ p ∈ pairs, weight (pairEdge p).1 ≤ weight (pairEdge p).2)
    (p : QuantumPair) (member : p ∈ pairs) :
    weight (pairEdge p).2 - weight (pairEdge p).1 ≤
      (pairs.map fun q => weight (pairEdge q).2 - weight (pairEdge q).1).sum := by
  induction pairs with
  | nil => simp at member
  | cons q rest ih =>
    have restMono r (h : r ∈ rest) := monotone r (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp member with rfl | inRest
    · have nonneg := sum_change_nonnegative rest weight restMono
      omega
    · have head := monotone q (by simp)
      have tail := ih restMono inRest
      omega

private noncomputable def reachWeight (basis : BigradedBasis) (start q : Int) : Int := by
  classical
  exact if PairingReachable basis start q then 1 else 0

private theorem reachWeight_mono {basis : BigradedBasis} {a b : Int} (start : Int)
    (edge : pairingEdge basis a b) : reachWeight basis start a ≤ reachWeight basis start b := by
  classical
  by_cases reachable : PairingReachable basis start a
  · simp [reachWeight,reachable,PairingReachable.step reachable edge]
  · simp only [reachWeight,reachable,ite_false]
    split <;> omega

/-- The quantum degree of a surviving class must be reachable from quantum zero
in the graph determined by the ordinary bidegrees. -/
theorem pairing_survivor_reachable (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) :
    PairingReachable (homologyDegrees b) 0 survivor := by
  let weight := reachWeight (homologyDegrees b) 0
  have balance := unit_pairing_weight_balance b unit shape weight
  have nonneg := sum_change_nonnegative pairs weight
    (fun p hp => reachWeight_mono 0 (pairEdges_supported shape p hp))
  classical
  apply Classical.byContradiction
  intro absent
  have start : weight 0 = 1 := by simp [weight,reachWeight,PairingReachable.refl]
  have finish : weight survivor = 0 := by simp [weight,reachWeight,absent]
  omega

/-- Restrict the canonical levels of a unit-Jones knot using only the ordinary
homology bidegrees. -/
theorem canonical_level_reachable (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ survivor : Int, (∀ q, canonicalClassAbove b q ↔ q ≤ survivor) ∧
      PairingReachable (homologyDegrees b) 0 survivor := by
  obtain ⟨survivor,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  exact ⟨survivor,filtration,pairing_survivor_reachable b unit shape⟩

/-- When the survivor is in degree zero, every actual pair edge has a return
path in the graph determined by the ordinary bidegrees. -/
theorem return_path_of_zero_survivor (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {pairs : List QuantumPair}
    (shape : (homologyDegrees b).Perm ((0,0) :: pairs.flatMap QuantumPair.degrees))
    (p : QuantumPair) (member : p ∈ pairs) :
    PairingReachable (homologyDegrees b) (pairEdge p).2 (pairEdge p).1 := by
  let weight := reachWeight (homologyDegrees b) (pairEdge p).2
  have balance := unit_pairing_weight_balance b unit shape weight
  have bound := change_le_sum pairs weight
    (fun q hq => reachWeight_mono _ (pairEdges_supported shape q hq)) p member
  classical
  apply Classical.byContradiction
  intro absent
  have finish : weight (pairEdge p).2 = 1 := by simp [weight,reachWeight,PairingReachable.refl]
  have start : weight (pairEdge p).1 = 0 := by simp [weight,reachWeight,absent]
  omega

/-- With canonical level zero, acyclicity of the possible pair edges forces
the ordinary reduced rank to be one. -/
theorem rank_one_of_acyclic_pairing_support (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (above : canonicalClassAbove b 0) (below : ¬ canonicalClassAbove b 1)
    (acyclic : ∀ a c, pairingEdge (homologyDegrees b) a c →
      ¬ PairingReachable (homologyDegrees b) c a) : (homologyDegrees b).length = 1 := by
  obtain ⟨s,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  have lower := (filtration 0).mp above
  have upper : ¬ 1 ≤ s := fun h => below ((filtration 1).mpr h)
  have h : s = 0 := by omega
  subst s
  cases pairs with
  | nil => simpa using shape.length_eq
  | cons p rest =>
    exact (acyclic _ _ (pairEdges_supported shape p (by simp))
      (return_path_of_zero_survivor b unit shape p (by simp))).elim

private theorem reachable_weight_le {basis : BigradedBasis} {start finish : Int}
    (reachable : PairingReachable basis start finish) (weight : Int → Int)
    (monotone : ∀ a c, pairingEdge basis a c → weight a ≤ weight c) : weight start ≤ weight finish := by
  induction reachable with
  | refl => exact Int.le_refl _
  | step _ edge ih => exact Int.le_trans ih (monotone _ _ edge)

/-- A strict potential on the possible pair edges certifies acyclicity. -/
def checkPairingPotential (basis : BigradedBasis) (weight : Int → Int) : Bool :=
  basis.all fun p => basis.all fun q =>
    if h : q.1 = p.1 + 1 ∧ p.2 + 2 ≤ q.2 then
      let edge := pairEdge ⟨p,q,h.1,h.2⟩
      decide (weight edge.1 < weight edge.2)
    else true

theorem pairingSupport_acyclic_of_check (basis : BigradedBasis) (weight : Int → Int)
    (checked : checkPairingPotential basis weight = true) :
    ∀ a c, pairingEdge basis a c → ¬ PairingReachable basis c a := by
  have strict (a c : Int) (edge : pairingEdge basis a c) : weight a < weight c := by
    obtain ⟨⟨source,target,adjacent,rise⟩,sourceIn,targetIn,ends⟩ := edge
    have atSource := List.all_eq_true.mp checked source sourceIn
    have atTarget := List.all_eq_true.mp atSource target targetIn
    have eligible : target.1 = source.1 + 1 ∧ source.2 + 2 ≤ target.2 := ⟨adjacent,rise⟩
    simp only [dite_eq_left eligible,ends,decide_eq_true_eq] at atTarget
    exact atTarget
  intro a c edge closed
  have returnLe := reachable_weight_le closed weight (fun x y h => Int.le_of_lt (strict x y h))
  exact Int.not_lt_of_ge returnLe (strict a c edge)

/-- Check the exact knot and unit-Jones conditions, then test whether the
homology has excess rank but no possible pairing cycle. -/
def checkJonesCounterexampleByPairingPotential (b : Braid) (weight : Int → Int) : Bool :=
  ClosurePermutation.cycleCount (b.word.map Crossing.index) == 1 &&
    CoefficientSupport.checkUnitJones b && (homologyDegrees b).length != 1 &&
      checkPairingPotential (homologyDegrees b) weight

/-- If the potential checker accepts, the accepted braid is a witness for
the challenge's counterexample statement. -/
theorem exists_counterexample_of_checkPairingPotential {b : Braid} {weight : Int → Int}
    (accepted : checkJonesCounterexampleByPairingPotential b weight = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c := by
  simp only [checkJonesCounterexampleByPairingPotential, Bool.and_eq_true, beq_iff_eq,
    CoefficientSupport.checkUnitJones_eq_true_iff, bne_iff_ne] at accepted
  obtain ⟨⟨⟨components,unit⟩,excessRank⟩,checked⟩ := accepted
  have knot : IsKnot b := by
    rw [IsKnot,ClosurePermutation.componentCount_eq_cycleCount b.word]
    exact components
  refine ⟨b,knot,unit,fun trivial => excessRank ?_⟩
  have above := canonicalClassAbove_of_isUnknot trivial 0
  have higher := canonicalClassAbove_of_isUnknot trivial 1
  exact rank_one_of_acyclic_pairing_support b knot unit (above.mpr (Int.le_refl 0))
    (fun h => by have hi := higher.mp h; omega) (pairingSupport_acyclic_of_check _ _ checked)

end Jones.Khovanov.Reduction
