import Proofs.BarNatanPairingDecomposition
import Proofs.BarNatanPairingParity

/-!
# Support of rank-five unit-Jones pairings

A closed walk consumes at least two recorded pairs. If the canonical
degree is nonzero and there are exactly two pairs, both belong to the
trail from zero to the canonical degree.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot

theorem RisingPair.end_sub_start (p : RisingPair) :
    p.endQuantum - p.startQuantum = paritySign p.source.1 * p.gap := by
  by_cases even : p.source.1 % 2 = 0
  · simp [RisingPair.endQuantum, RisingPair.startQuantum, paritySign, RisingPair.gap, even]
  · simp [RisingPair.endQuantum, RisingPair.startQuantum, paritySign, RisingPair.gap, even]
    omega

theorem RisingPair.start_ne_end (p : RisingPair) : p.startQuantum ≠ p.endQuantum := by
  have rise := p.quantum
  by_cases even : p.source.1 % 2 = 0 <;>
    simp [RisingPair.startQuantum, RisingPair.endQuantum, even] <;> omega

theorem PairWalk.closed_length_ge_two {q : Int} {xs : List RisingPair}
    (walk : PairWalk q xs q) (nonempty : xs ≠ []) : 2 ≤ xs.length := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons p tail =>
    cases tail with
    | nil =>
      obtain ⟨start, rest⟩ := PairWalk.cons_iff.mp walk
      exact (p.start_ne_end (start.symm.trans (PairWalk.nil_iff.mp rest).symm)).elim
    | cons r tail => simp

private theorem filtration_threshold_unique (F : Int → Prop) {q r : Int}
    (first : ∀ cutoff, F cutoff ↔ cutoff ≤ q) (second : ∀ cutoff, F cutoff ↔ cutoff ≤ r) : q = r :=
  Int.le_antisymm ((second q).mp ((first q).mpr (Int.le_refl _)))
    ((first r).mp ((second r).mpr (Int.le_refl _)))

private theorem list_length_two {xs : List α} (size : xs.length = 2) : ∃ a b, xs = [a,b] := by
  cases xs with
  | nil => simp at size
  | cons a rest =>
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (by simpa using size : rest.length = 1)
    exact ⟨a, b, rfl⟩

/-- At nonzero canonical degree the two pairs in ordinary reduced rank
five form a single directed trail. Its signed gaps sum to that degree. -/
theorem unitJones_rank_five_nonzero_path (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (q : Int) (nonzero : q ≠ 0)
    (filtered : ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2)
      cutoff (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q) :
    ∃ p r : RisingPair, (braidPairing b).pairs.Perm [p,r] ∧
      p.startQuantum = 0 ∧ p.endQuantum = r.startQuantum ∧ r.endQuantum = q ∧
      q % 2 = 0 ∧ q = paritySign p.source.1 * p.gap + paritySign r.source.1 * r.gap := by
  obtain ⟨degree, trail, closed, degreeFiltered, perm, walk, _, areClosed⟩ :=
    unitJones_pairing_decomposition b knot unit
  have same := filtration_threshold_unique _ degreeFiltered filtered
  subst degree
  have trailPositive : 0 < trail.length := by
    apply List.length_pos_iff.mpr
    intro empty
    rw [empty] at walk
    exact nonzero (PairWalk.nil_iff.mp walk).symm
  have length := perm.length_eq
  rw [List.length_append] at length
  have pairCount : (braidPairing b).pairs.length = 2 := by
    have size := homologyDegrees_length_eq_pairs b knot
    omega
  have noClosed : closed = [] := by
    cases closed with
    | nil => rfl
    | cons cycle cycles =>
      obtain ⟨nonempty, v, cycleWalk⟩ := areClosed cycle List.mem_cons_self
      have two := cycleWalk.closed_length_ge_two nonempty
      simp only [List.flatten_cons, List.length_append, pairCount] at length
      omega
  subst closed
  simp only [List.flatten_nil, List.append_nil] at perm
  obtain ⟨p, r, rfl⟩ := list_length_two (perm.length_eq.symm.trans pairCount)
  obtain ⟨start, rest⟩ := PairWalk.cons_iff.mp walk
  obtain ⟨middle, last⟩ := PairWalk.cons_iff.mp rest
  have finish := PairWalk.nil_iff.mp last
  obtain ⟨evenDegree, even, evenFiltered⟩ := canonical_filtration_even b knot
  have evenSame := filtration_threshold_unique _ evenFiltered filtered
  subst evenDegree
  refine ⟨p, r, perm, start.symm, middle, finish, even, ?_⟩
  rw [← p.end_sub_start, ← r.end_sub_start, ← start, ← middle, finish]
  omega

/-- At rank five and canonical degree of absolute value two, the pair
gaps differ by two and the pairs have opposite source parity. -/
theorem unitJones_rank_five_at_filtration_two (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (q : Int) (nearZero : q = 2 ∨ q = -2)
    (filtered : ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2)
      cutoff (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ q) :
    ∃ p r : RisingPair, (braidPairing b).pairs.Perm [p,r] ∧
      p.source.1 % 2 ≠ r.source.1 % 2 ∧ (p.gap = r.gap + 2 ∨ r.gap = p.gap + 2) := by
  obtain ⟨p, r, perm, _, _, _, _, sum⟩ := unitJones_rank_five_nonzero_path b knot unit rank q (by omega) filtered
  have pBound := pair_gap_ge_two b knot (perm.mem_iff.mpr (by simp : p ∈ [p,r]))
  have rBound := pair_gap_ge_two b knot (perm.mem_iff.mpr (by simp : r ∈ [p,r]))
  refine ⟨p, r, perm, ?_⟩
  by_cases pParity : p.source.1 % 2 = 0 <;> by_cases rParity : r.source.1 % 2 = 0 <;>
    simp [paritySign, pParity, rParity] at sum <;> omega

end Jones.Khovanov.Reduction
