import Proofs.BarNatanReducedModel

/-! Decompose the certified ordinary homology bidegrees into filtered cancellation pairs. -/

namespace Jones.Khovanov.Reduction

open Pivot

/-- The canonical nonzero class has a representative in quantum degrees at least `r`. -/
def canonicalClassAbove (b : Braid) (r : Int) : Prop :=
  (BarNatanConjugation.monomialComplex b.word).classAbove (fun s => s.bidegree.2) r
    (BarNatanConjugation.monomialClass b true)

/-- The entire ordinary reduced homology basis, with multiplicities,
consists of one survivor and pairs with strictly increasing quantum degree.
The survivor records the filtration level of the canonical class. -/
theorem homology_degree_pairing (b : Braid) (knot : IsKnot b) :
    ∃ (survivor : Int) (pairs : List QuantumPair),
      (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees) ∧
        ∀ r, canonicalClassAbove b r ↔ r ≤ survivor := by
  let c := (braidNormalForm b).terminal
  let m := braidFilteredModel b
  obtain ⟨q,pairs,h,level⟩ := degree_pairing c.nodes c.nodup c.complete c.degree (transferredOneCoordinate b knot)
    m.homologicalShift m.raises (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  exact ⟨q,pairs,h,fun r => m.classAbove_iff.trans (level r)⟩

private theorem paritySign_succ (i : Int) : paritySign (i + 1) = -paritySign i := by
  unfold paritySign
  split <;> split <;> omega

private theorem rankEuler_cons (g : Int × Int) (rest : BigradedBasis) (q : Int) :
    rankEulerCoefficient (g :: rest) q =
      (if g.2 = q then paritySign g.1 else 0) + rankEulerCoefficient rest q := by
  unfold rankEulerCoefficient parityRank paritySign
  by_cases hq : g.2 = q
  · by_cases even : g.1 % 2 = 0
    · simp [hq, even]
      omega
    · have odd : g.1 % 2 = 1 := by omega
      simp [hq, odd]
      omega
  · simp [hq]

/-- Signed Euler contribution of the two ends of a quantum-raising pair. -/
def _root_.Jones.Khovanov.Pivot.QuantumPair.eulerContribution (p : QuantumPair) (q : Int) : Int :=
  paritySign p.source.1 * ((if p.source.2 = q then 1 else 0) - (if p.target.2 = q then 1 else 0))

private theorem pair_euler (p : QuantumPair) (rest : BigradedBasis) (q : Int) :
    rankEulerCoefficient (p.degrees ++ rest) q = p.eulerContribution q + rankEulerCoefficient rest q := by
  simp only [QuantumPair.degrees, List.cons_append, List.nil_append, rankEuler_cons,
    QuantumPair.eulerContribution, p.adjacent, paritySign_succ]
  by_cases hs : p.source.2 = q <;> by_cases ht : p.target.2 = q <;> simp [hs, ht] <;> omega

private theorem pairs_euler (pairs : List QuantumPair) (q : Int) :
    rankEulerCoefficient (pairs.flatMap QuantumPair.degrees) q =
      (pairs.map (fun p => p.eulerContribution q)).sum := by
  induction pairs with
  | nil => rfl
  | cons p rest ih => rw [List.flatMap_cons, pair_euler, ih, List.map_cons, List.sum_cons]

private theorem rankEuler_perm {left right : BigradedBasis} (h : left.Perm right) (q : Int) :
    rankEulerCoefficient left q = rankEulerCoefficient right q := by
  unfold rankEulerCoefficient parityRank
  rw [h.countP_eq, h.countP_eq]

/-- The signed balance depends only on the degree multiset of the chosen pairs. -/
theorem unit_jones_pairing_balance (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    {survivor : Int} {pairs : List QuantumPair}
    (h : (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) (q : Int) :
    (pairs.map (fun p => p.eulerContribution q)).sum =
      oneCoefficient q - (if survivor = q then 1 else 0) := by
  have he := (homology_euler b q).trans (congrFun ((jonesCoefficient_eq_one_iff b).mp unit) q)
  rw [rankEuler_perm h q, rankEuler_cons, pairs_euler] at he
  simp only [paritySign, Int.zero_emod, ite_true] at he
  omega

/-- For a unit Jones knot the signed contributions of the paired generators
in each quantum degree are exactly the difference between the unit coefficient
and the survivor's contribution. -/
theorem unit_jones_degree_pairing (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) :
    ∃ (survivor : Int) (pairs : List QuantumPair),
      (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees) ∧
      (∀ r, canonicalClassAbove b r ↔ r ≤ survivor) ∧
      ∀ q, (pairs.map (fun p => p.eulerContribution q)).sum =
        oneCoefficient q - (if survivor = q then 1 else 0) := by
  obtain ⟨survivor,pairs,h,level⟩ := homology_degree_pairing b knot
  exact ⟨survivor,pairs,h,level,unit_jones_pairing_balance b unit h⟩

private theorem pair_degrees_length (pairs : List QuantumPair) :
    (pairs.flatMap QuantumPair.degrees).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.flatMap_cons, List.length_append, QuantumPair.degrees, List.length_cons,
      List.length_nil, ih]
    omega

/-- In the rank-three case, the only pair connects quantum degree zero
with the nonzero quantum degree of the homological degree-zero survivor. -/
theorem rank_three_unit_jones_degree_pairing (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 3) :
    ∃ (q : Int) (p : QuantumPair), (homologyDegrees b).Perm [(0,q), p.source, p.target] ∧
      (∀ r, canonicalClassAbove b r ↔ r ≤ q) ∧
      ((p.source.2 = 0 ∧ p.source.1 % 2 = 0 ∧ p.target.2 = q ∧ 2 ≤ q) ∨
       (p.target.2 = 0 ∧ p.source.1 % 2 = 1 ∧ p.source.2 = q ∧ q ≤ -2)) := by
  obtain ⟨q,pairs,h,level,balance⟩ := unit_jones_degree_pairing b knot unit
  have size := h.length_eq
  rw [rank, List.length_cons, pair_degrees_length] at size
  obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp (by omega : pairs.length = 1)
  have ordered := p.quantumRise
  have ne : p.source.2 ≠ p.target.2 := by omega
  have source := balance p.source.2
  have target := balance p.target.2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero,
    QuantumPair.eulerContribution, oneCoefficient, ne, Ne.symm ne] at source target
  refine ⟨q,p,h,level,?_⟩
  by_cases even : p.source.1 % 2 = 0
  · have source₀ : p.source.2 = 0 := by
      apply Classical.byContradiction
      intro nz
      simp [paritySign, even, nz] at source
      split at source <;> omega
    have targetNZ : p.target.2 ≠ 0 := fun eq => ne (source₀.trans eq.symm)
    have survivor : p.target.2 = q := by
      apply Classical.byContradiction
      intro nq
      simp [paritySign, even, targetNZ, Ne.symm nq] at target
    exact .inl ⟨source₀,even,survivor,by omega⟩
  · have odd : p.source.1 % 2 = 1 := by omega
    have target₀ : p.target.2 = 0 := by
      apply Classical.byContradiction
      intro nz
      simp [paritySign, even, nz] at target
      split at target <;> omega
    have sourceNZ : p.source.2 ≠ 0 := fun eq => ne (eq.trans target₀.symm)
    have survivor : p.source.2 = q := by
      apply Classical.byContradiction
      intro nq
      simp [paritySign, even, sourceNZ, Ne.symm nq] at source
    exact .inr ⟨target₀,odd,survivor,by omega⟩

/-- A unit-Jones knot whose canonical class has filtration level in
`[-1, 1]` cannot have ordinary reduced rank three. -/
theorem rank_ne_three_of_canonical_filtration (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (above : canonicalClassAbove b (-1)) (below : ¬ canonicalClassAbove b 2) :
    (homologyDegrees b).length ≠ 3 := by
  intro rank
  obtain ⟨q,_,_,level,h⟩ := rank_three_unit_jones_degree_pairing b knot unit rank
  rcases h with ⟨_,_,_,raised⟩ | ⟨_,_,_,lowered⟩
  · exact below ((level 2).mpr raised)
  · have hq := (level (-1)).mp above
    omega

theorem rank_one_or_at_least_five_of_canonical_filtration (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (above : canonicalClassAbove b (-1)) (below : ¬ canonicalClassAbove b 2) :
    (homologyDegrees b).length = 1 ∨ 5 ≤ (homologyDegrees b).length := by
  obtain ⟨_,pairs,h,_⟩ := homology_degree_pairing b knot
  have size := h.length_eq
  rw [List.length_cons, pair_degrees_length] at size
  have noThree := rank_ne_three_of_canonical_filtration b knot unit above below
  omega

end Jones.Khovanov.Reduction
