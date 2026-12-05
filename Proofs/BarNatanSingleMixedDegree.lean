import Proofs.BarNatanPairingSupport

/-!
# Unit Jones with at most one mixed quantum degree

Each pair is oriented from its even endpoint to its odd endpoint.
Unit Jones requires an even generator wherever an odd generator occurs.
If the mixed quantum support is a singleton, every edge ends there.
-/

namespace Jones.Khovanov.Reduction

open ConcreteCube Pivot

private theorem RisingPair.odd_end (p : RisingPair) :
    ∃ g ∈ p.degrees, g.2 = p.endQuantum ∧ g.1 % 2 = 1 := by
  by_cases even : p.source.1 % 2 = 0
  · have next := p.homological
    exact ⟨p.target, by simp [RisingPair.degrees], by simp [RisingPair.endQuantum, even], by omega⟩
  · exact ⟨p.source, by simp [RisingPair.degrees], by simp [RisingPair.endQuantum, even], by omega⟩

/-- If only quantum degree `m` may contain both homological parities,
the ordinary reduced rank is one or three. In rank three, `m` is
nonzero and supports the canonical survivor in homological degree zero. -/
theorem unitJones_rank_eq_one_or_three_of_single_mixed_degree (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (m : Int)
    (mixed : ∀ j, 0 < parityRank (homologyDegrees b) j 0 →
      0 < parityRank (homologyDegrees b) j 1 → j = m) :
    (homologyDegrees b).length = 1 ∨
      ((homologyDegrees b).length = 3 ∧ m ≠ 0 ∧ (0,m) ∈ homologyDegrees b ∧
        ∀ cutoff, (BarNatanFiltered.complex b.word).classFiltered (fun s => s.bidegree.2) cutoff
          (BarNatanFiltered.classOfCoefficient b true) ↔ cutoff ≤ m) := by
  obtain ⟨q, perm, filtered, balance⟩ := unitJones_pairing_canonical_balance b knot unit
  have unitEuler : rankEulerCoefficient (homologyDegrees b) = oneCoefficient :=
    (funext (homology_euler b)).trans ((jonesCoefficient_eq_one_iff b).mp unit)
  let w (j : Int) : Int := if j = m then 1 else 0
  have atM (p : RisingPair) (hp : p ∈ (braidPairing b).pairs) : p.endQuantum = m := by
    obtain ⟨g, hg, quantum, odd⟩ := p.odd_end
    have member := perm.mem_iff.mpr (List.mem_append_left [(0,q)] (List.mem_flatMap.mpr ⟨p,hp,hg⟩))
    have oddRank : 0 < parityRank (homologyDegrees b) p.endQuantum 1 := by
      apply List.countP_pos_iff.mpr
      exact ⟨g, member, by simp [quantum, odd]⟩
    have nonnegative : 0 ≤ rankEulerCoefficient (homologyDegrees b) p.endQuantum := by
      rw [unitEuler]
      unfold oneCoefficient
      split <;> decide
    unfold rankEulerCoefficient at nonnegative
    exact mixed _ (by omega) oddRank
  have mapWeight : ((braidPairing b).pairs.map fun p => p.weightedContribution w) =
      (braidPairing b).pairs.map (fun _ => (-1 : Int)) := by
    apply List.map_congr_left
    intro p hp
    have finish := atM p hp
    have start : p.startQuantum ≠ m := fun h => p.start_ne_end (h.trans finish.symm)
    simp [p.weightedContribution_oriented, w, start, finish]
  have count := balance w
  rw [mapWeight] at count
  have pairCount : -((braidPairing b).pairs.length : Int) = w 0 - w q := by
    have sum : ((braidPairing b).pairs.map (fun _ => (-1 : Int))).sum =
        -((braidPairing b).pairs.length : Int) := by
      rw [List.map_const', List.sum_replicate_int, Int.mul_neg, Int.mul_one]
    exact sum.symm.trans count
  have size := homologyDegrees_length_eq_pairs b knot
  by_cases terminal : q = m <;> by_cases root : 0 = m <;>
    simp [w, terminal, root] at pairCount
  · exact .inl (by omega)
  · have rank : (homologyDegrees b).length = 3 := by omega
    subst m
    exact .inr ⟨rank, Ne.symm root, perm.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self), filtered⟩
  · omega
  · exact .inl (by simpa [pairCount] using size)

/-- If the homological degree zero support is confined to quantum
degree zero, one mixed quantum degree cannot support extra rank. -/
theorem unitJones_rank_one_of_single_mixed_degree (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (m : Int)
    (mixed : ∀ j, 0 < parityRank (homologyDegrees b) j 0 →
      0 < parityRank (homologyDegrees b) j 1 → j = m)
    (degreeZero : ∀ j, (0,j) ∈ homologyDegrees b → j = 0) :
    (homologyDegrees b).length = 1 := by
  rcases unitJones_rank_eq_one_or_three_of_single_mixed_degree b knot unit m mixed with one | ⟨_, ne, member, _⟩
  · exact one
  · exact (ne (degreeZero m member)).elim

end Jones.Khovanov.Reduction
