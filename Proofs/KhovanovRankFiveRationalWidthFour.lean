import Proofs.KhovanovRankFiveRationalDegrees
import Proofs.KhovanovRankFiveWidthFourTables

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube (State)
open RationalFiltration (PolynomialPivotDegrees)

/-- At rational ranks five and ten and unit Jones, a diagonal interval
of width four forces torsion exponents two and two or two and three.
The nonzero filtration levels have the corresponding ordered bidegree
tables. At level zero the two exponent-two pairs share quantum endpoints
and their source homological degrees differ by one. -/
theorem rank_five_rational_width_four (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (reducedRank : (reducedComplex b.word).HasRank 5)
    (unreducedRank : (unreducedComplex b.word).HasRank 10) (lo : Int)
    (narrow : ∀ q, (reducedComplex b.word).HasNonzeroClassInDegree State.bidegree q →
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 4) :
    let s := rationalCanonicalLevel b knot
    ∃ (powers : Fin 2 → Nat) (grades : PolynomialPivotDegrees 1 powers),
      Nonempty (CyclicHomologyComparison b.word powers) ∧
      Nonempty (RationalHomology.HomogeneousHomologyBasis (reducedComplex b.word) State.bidegree grades.table) ∧
      grades.free = [(0,s)] ∧
      ((s = 0 ∧ powers 0 = 2 ∧ powers 1 = 2 ∧ (grades.source 0).2 = (grades.source 1).2 ∧
          ((grades.source 0).1 = (grades.source 1).1 + 1 ∨ (grades.source 1).1 = (grades.source 0).1 + 1)) ∨
       ((∃ tab, (s,tab) ∈ Reduction.widthFourPathTables ∧ grades.table.Perm tab) ∧
        (((s = 8 ∨ s = -8) ∧ powers 0 = 2 ∧ powers 1 = 2) ∨
         ((s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10) ∧
          ((powers 0 = 2 ∧ powers 1 = 3) ∨ (powers 0 = 3 ∧ powers 1 = 2)))))) := by
  let s := rationalCanonicalLevel b knot
  obtain ⟨powers,grades,comparison,⟨basis⟩,enough,free,_,_,zeroLevel,path⟩ :=
    rank_five_rational_pivot_degrees_with_filtration b knot unit reducedRank unreducedRank
  have listed := table_of_two grades free
  have within (q : Int × Int) (member : q ∈ grades.table) :
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 4 :=
    narrow q ((basis.mem_table_iff q).mp member)
  have bothEnds (i : Fin 2) : grades.source i ∈ grades.table ∧ grades.target i ∈ grades.table := by
    rw [listed]
    have cases : i = 0 ∨ i = 1 := by
      have bound := i.isLt
      have vals : i.val = 0 ∨ i.val = 1 := by omega
      exact vals.elim (fun h => .inl (Fin.ext h)) (fun h => .inr (Fin.ext h))
    rcases cases with rfl | rfl <;> simp
  have short (i : Fin 2) : powers i = 2 ∨ powers i = 3 := by
    have loBound := (within _ (bothEnds i).1).1
    have hiBound := (within _ (bothEnds i).2).2
    have large := enough i
    change (grades.source i).2 + 2 * (powers i : Int) - 2 * ((grades.source i).1 + 1) ≤ lo + 4 at hiBound
    omega
  refine ⟨powers,grades,comparison,⟨basis⟩,free,?_⟩
  by_cases zero : s = 0
  · obtain ⟨same,quanta,signs⟩ := zeroLevel zero
    have source0 := within _ (bothEnds 0).1
    have source1 := within _ (bothEnds 1).1
    have target0 := (within _ (bothEnds 0).2).2
    have target1 := (within _ (bothEnds 1).2).2
    change (grades.source 0).2 + 2 * (powers 0 : Int) - 2 * ((grades.source 0).1 + 1) ≤ lo + 4 at target0
    change (grades.source 1).2 + 2 * (powers 1 : Int) - 2 * ((grades.source 1).1 + 1) ≤ lo + 4 at target1
    have distinct : (grades.source 0).1 ≠ (grades.source 1).1 := by
      intro eq
      rw [eq] at signs
      unfold paritySign at signs
      split at signs <;> omega
    have p0 : powers 0 = 2 := by rcases short 0 with h | h <;> omega
    exact .inl ⟨zero,p0,same ▸ p0,quanta,by omega⟩
  · let pair (i : Fin 2) : Pivot.QuantumPair := ⟨grades.source i, grades.target i, rfl, by
      change (grades.source i).2 + 2 ≤ (grades.source i).2 + 2 * (powers i : Int)
      have := enough i
      omega⟩
    have classify (i j : Fin 2) (perm : grades.table.Perm [(0,s),(pair i).source,(pair i).target,(pair j).source,(pair j).target])
        (start : Reduction.edgeStart (pair i) = 0)
        (join : Reduction.edgeEnd (pair i) = Reduction.edgeStart (pair j)) (finish : Reduction.edgeEnd (pair j) = s) :
        let tab := [(0,s),(pair i).source,(pair i).target,(pair j).source,(pair j).target]
        (s,tab) ∈ Reduction.widthFourPathTables ∧
          (((s = 8 ∨ s = -8) ∧ powers i = 2 ∧ powers j = 2) ∨
           ((s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10) ∧
            ((powers i = 2 ∧ powers j = 3) ∨ (powers i = 3 ∧ powers j = 2)))) := by
      have gap (k : Fin 2) : (pair k).target.2 - (pair k).source.2 = 2 * (powers k : Int) := by
        change (grades.source k).2 + 2 * (powers k : Int) - (grades.source k).2 = _
        omega
      have even (k : Fin 2) : (pair k).target.2 % 2 = (pair k).source.2 % 2 := by
        have := gap k
        omega
      have entry := Reduction.widthFourPathTables_complete s lo (pair i) (pair j)
        (fun g hg => within g (perm.mem_iff.mpr hg)) (by rw [gap]; have := enough i; omega)
        (by rw [gap]; have := enough j; omega) (even i) (even j) zero start join finish
      have shape := Reduction.widthFourPathTables_length_pairing _ entry
      change (((s = 8 ∨ s = -8) ∧ (pair i).target.2 - (pair i).source.2 = 4 ∧
          (pair j).target.2 - (pair j).source.2 = 4) ∨
        ((s = 2 ∨ s = -2 ∨ s = 10 ∨ s = -10) ∧
          (((pair i).target.2 - (pair i).source.2 = 4 ∧ (pair j).target.2 - (pair j).source.2 = 6) ∨
           ((pair i).target.2 - (pair i).source.2 = 6 ∧ (pair j).target.2 - (pair j).source.2 = 4)))) at shape
      rw [gap, gap] at shape
      exact ⟨entry,by omega⟩
    have original : grades.table.Perm [(0,s),(pair 0).source,(pair 0).target,(pair 1).source,(pair 1).target] :=
      List.Perm.of_eq listed
    have swapped := original.trans (Reduction.pair_table_swap s (pair 0) (pair 1))
    rcases path zero with ⟨start,join,finish⟩ | ⟨start,join,finish⟩
    · obtain ⟨entry,shape⟩ := classify 0 1 original start join finish
      exact .inr ⟨⟨_,entry,original⟩,shape⟩
    · obtain ⟨entry,shape⟩ := classify 1 0 swapped start join finish
      exact .inr ⟨⟨_,entry,swapped⟩,by omega⟩

end Jones.Khovanov.RationalBarNatan
