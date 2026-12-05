import Proofs.BarNatanPairingDecomposition
import Proofs.KhovanovHomologyQuantumParity

/-! Rank-five support from the signed Bar–Natan trail. -/

namespace Jones.Khovanov.Reduction

open Pivot

theorem _root_.Jones.Khovanov.Pivot.QuantumPair.end_sub_start (p : QuantumPair) :
    p.endQuantum - p.startQuantum = paritySign p.source.1 * (p.target.2-p.source.2) := by
  by_cases even : p.source.1 % 2 = 0
  · simp [QuantumPair.endQuantum,QuantumPair.startQuantum,paritySign,even]
  · simp [QuantumPair.endQuantum,QuantumPair.startQuantum,paritySign,even]
    omega

theorem _root_.Jones.Khovanov.Pivot.QuantumPair.start_ne_end (p : QuantumPair) :
    p.startQuantum ≠ p.endQuantum := by
  have rise := p.quantumRise
  by_cases even : p.source.1 % 2 = 0 <;>
    simp [QuantumPair.startQuantum,QuantumPair.endQuantum,even] <;> omega

theorem PairWalk.closed_length_ge_two {q : Int} {xs : List QuantumPair}
    (walk : PairWalk q xs q) (nonempty : xs ≠ []) : 2 ≤ xs.length := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons p tail =>
    cases tail with
    | nil =>
      obtain ⟨start,rest⟩ := PairWalk.cons_iff.mp walk
      exact (p.start_ne_end (start.symm.trans (PairWalk.nil_iff.mp rest).symm)).elim
    | cons r tail => simp

private theorem pair_degrees_length (pairs : List QuantumPair) :
    (pairs.flatMap QuantumPair.degrees).length = 2 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p tail ih => simp [QuantumPair.degrees,ih]; omega

/-- At nonzero canonical degree the two pairs in ordinary reduced rank
five form a single directed trail. Its signed gaps sum to that degree. -/
theorem unitJones_rank_five_nonzero_path (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (q : Int) (nonzero : q ≠ 0) (filtered : ∀ cutoff, canonicalClassAbove b cutoff ↔ cutoff ≤ q) :
    ∃ p r : QuantumPair, (homologyDegrees b).Perm ((0,q) :: [p,r].flatMap QuantumPair.degrees) ∧
      p.startQuantum = 0 ∧ p.endQuantum = r.startQuantum ∧ r.endQuantum = q ∧
      q % 2 = 0 ∧
      q = paritySign p.source.1 * (p.target.2-p.source.2) +
        paritySign r.source.1 * (r.target.2-r.source.2) := by
  obtain ⟨degree,trail,closed,degreeFiltered,shape,walk,_,areClosed⟩ :=
    unitJones_canonical_pairing_decomposition b knot unit
  have same : degree = q :=
    Int.le_antisymm ((filtered degree).mp ((degreeFiltered degree).mpr (Int.le_refl _)))
      ((degreeFiltered q).mp ((filtered q).mpr (Int.le_refl _)))
  subst degree
  have trailPositive : 0 < trail.length := by
    apply List.length_pos_iff.mpr
    intro empty
    rw [empty] at walk
    exact nonzero (PairWalk.nil_iff.mp walk).symm
  have length := shape.length_eq
  rw [rank,List.length_cons,pair_degrees_length,List.length_append] at length
  have noClosed : closed = [] := by
    cases closed with
    | nil => rfl
    | cons cycle cycles =>
      obtain ⟨nonempty,v,cycleWalk⟩ := areClosed cycle List.mem_cons_self
      have two := cycleWalk.closed_length_ge_two nonempty
      simp only [List.flatten_cons,List.length_append] at length
      omega
  subst closed
  simp only [List.flatten_nil,List.append_nil] at shape
  let trailLength : trail.length = 2 := by
    simp only [List.flatten_nil,List.length_nil,Nat.add_zero] at length
    omega
  let p := trail[0]'(trailLength ▸ by decide)
  let r := trail[1]'(trailLength ▸ by decide)
  have exactTrail : trail = [p,r] := List.eq_getElem_of_length_eq_two trail trailLength
  rw [exactTrail] at shape walk
  obtain ⟨start,rest⟩ := PairWalk.cons_iff.mp walk
  obtain ⟨middle,last⟩ := PairWalk.cons_iff.mp rest
  have finish := PairWalk.nil_iff.mp last
  have even := homology_degree_quantum_even b knot (g := (0,q)) (shape.mem_iff.mpr (by simp))
  refine ⟨p,r,shape,start.symm,middle,finish,even,?_⟩
  rw [← p.end_sub_start,← r.end_sub_start,← start,← middle,finish]
  omega

/-- At rank five and canonical degree of absolute value two, the pair
gaps differ by two and the pairs have opposite source parity. -/
theorem unitJones_rank_five_at_filtration_two (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (q : Int) (nearZero : q = 2 ∨ q = -2) (filtered : ∀ cutoff, canonicalClassAbove b cutoff ↔ cutoff ≤ q) :
    ∃ p r : QuantumPair, (homologyDegrees b).Perm ((0,q) :: [p,r].flatMap QuantumPair.degrees) ∧
      p.source.1 % 2 ≠ r.source.1 % 2 ∧
      (p.target.2-p.source.2 = r.target.2-r.source.2+2 ∨
        r.target.2-r.source.2 = p.target.2-p.source.2+2) := by
  obtain ⟨p,r,shape,_,_,_,_,sum⟩ :=
    unitJones_rank_five_nonzero_path b knot unit rank q (by omega) filtered
  have pBound := p.quantumRise
  have rBound := r.quantumRise
  refine ⟨p,r,shape,?_⟩
  by_cases pParity : p.source.1 % 2 = 0 <;> by_cases rParity : r.source.1 % 2 = 0 <;>
    simp [paritySign,pParity,rParity] at sum <;> omega

#print axioms unitJones_rank_five_nonzero_path
#print axioms unitJones_rank_five_at_filtration_two

end Jones.Khovanov.Reduction
