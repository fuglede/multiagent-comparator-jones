import Proofs.KhovanovRankFiveRationalDegrees

namespace Jones.Khovanov.RationalBarNatan

open ConcreteCube ChainBasis ResolutionComponents SmoothingOrientation

variable {n : Nat}

private theorem componentCount_le_cups (rs : List (SmoothRow n)) :
    componentCount (rs.map toRouting) ≤ n + 1 + rs.countP Prod.snd := by
  suffices ∀ k (rows : List (SmoothRow n)), rows.countP Prod.snd = k →
      componentCount (rows.map toRouting) ≤ n + 1 + k from this _ rs rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro rows count
    by_cases h : k = 0
    · rw [h, componentCount_all_vertical]
      · omega
      · intro row member
        obtain ⟨⟨i,b⟩,present,rfl⟩ := List.mem_map.mp member
        have falseBit : b = false :=
          Bool.eq_false_iff.mpr ((List.countP_eq_zero.mp (count.trans h)) _ present)
        simp [toRouting, falseBit]
    · obtain ⟨⟨i,b⟩,mem,bit⟩ := List.countP_pos_iff.mp (by omega : 0 < rows.countP Prod.snd)
      change b = true at bit
      subst b
      obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨inRange,indexed⟩ := List.getElem?_eq_some_iff.mp atJ
      let before := rows.set j (i,false)
      have atBefore : before[j]? = some (i,false) := List.getElem?_set_self inRange
      have reversed : before.set j (i,true) = rows := by
        dsimp only [before]
        rw [List.set_set, ← indexed, List.set_getElem_self]
      have smaller : before.countP Prod.snd = k - 1 := by
        dsimp only [before]
        rw [List.countP_set inRange, indexed, count]
        rfl
      have previous := ih (k - 1) (by omega) before smaller
      have switch := componentCount_switch before atBefore
      dsimp at switch
      rw [reversed] at switch
      rcases switch with eq | eq <;> omega

private theorem cup_count_bounds (word : BraidWord n) (bits : Fin word.length → Bool) :
    let cups := (orientedRows word bits).countP Prod.snd
    cups ≤ codeHeight bits + negativeCrossings word ∧
      cups + codeHeight bits + negativeCrossings word ≤ 2 * word.length := by
  induction word with
  | nil => simp [orientedRows, codeHeight, negativeCrossings]
  | cons c word ih =>
    let tail : Fin word.length → Bool := fun i => bits i.succ
    obtain ⟨low,high⟩ := ih tail
    have rowsCons : orientedRows (c :: word) bits = atCrossing (c :: word) bits 0 :: orientedRows word tail := by
      rw [orientedRows, List.ofFn_succ]
      rfl
    have heightCons : codeHeight bits = codeHeight tail + (if bits 0 then 1 else 0) := by
      rw [codeHeight, List.ofFn_succ, List.countP_cons]
      rfl
    dsimp only
    rw [rowsCons, heightCons, List.countP_cons]
    cases sign : c.sign <;> cases chosen : bits 0 <;>
      simp [atCrossing, negativeCrossings, sign, chosen] at * <;> omega

/-- The strand gaps plus twice the smaller crossing-sign count. -/
def degreeZeroQuantumRadius (word : BraidWord n) : Int :=
  n + 2 * (min (negativeCrossings word) (word.length - negativeCrossings word) : Nat)

/-- Quantum degrees in homological degree zero are bounded by
the writhe and the maximum number of cap-and-cup smoothings. -/
theorem state_quantum_bounds_at_zero {word : BraidWord n} (t : State word) (zero : t.bidegree.1 = 0) :
    writhe word - degreeZeroQuantumRadius word ≤ t.bidegree.2 ∧
      t.bidegree.2 ≤ writhe word + degreeZeroQuantumRadius word := by
  change homologicalDegree word t.height = 0 at zero
  have height : codeHeight t.bits = negativeCrossings word := by
    simp only [homologicalDegree, State.height] at zero
    omega
  obtain ⟨low,high⟩ := cup_count_bounds word t.bits
  rw [height] at low high
  have cups : (orientedRows word t.bits).countP Prod.snd ≤
      2 * min (negativeCrossings word) (word.length - negativeCrossings word) := by
    rw [Nat.min_def]
    split <;> omega
  have circles := componentCount_le_cups (orientedRows word t.bits)
  change componentCount (rows word t.bits) ≤ _ at circles
  have valid := (mem_labelings_iff _ _).mp t.valid
  have len : t.labels.length = componentCount (rows word t.bits) := by
    rw [← closedComponents_length, ← valid.1, List.length_map]
  have xLower : 0 < t.labels.countP Prod.snd := by
    obtain ⟨c,member,marked,_⟩ := marked_vertex_unique_block (rows word t.bits)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (valid.1 ▸ member)
    exact List.countP_pos_iff.mpr ⟨p,hp,valid.2 p hp marked⟩
  have xUpper : t.labels.countP Prod.snd ≤ componentCount (rows word t.bits) :=
    len ▸ List.countP_le_length
  unfold degreeZeroQuantumRadius
  change _ ≤ quantumShift word t.height + labelDegree t.labels ∧
    quantumShift word t.height + labelDegree t.labels ≤ _
  rw [quantumShift, zero, Int.zero_add, labelDegree_eq_of_resolution _ t.valid]
  omega

/-- A bound for the rational Bar–Natan filtration level of any braid
presentation, obtained from its degree-zero reduced states. -/
theorem rationalCanonicalLevel_braid_bounds (b : Braid) (knot : IsKnot b) :
    writhe b.word - degreeZeroQuantumRadius b.word ≤ rationalCanonicalLevel b knot ∧
      rationalCanonicalLevel b knot ≤ writhe b.word + degreeZeroQuantumRadius b.word := by
  obtain ⟨t,degree⟩ := exists_state_at_rationalCanonicalLevel b knot
  have bound := state_quantum_bounds_at_zero t (congrArg Prod.fst degree)
  rw [congrArg Prod.snd degree] at bound
  exact bound

/-- When the whole degree-zero quantum interval lies strictly between
minus eight and eight, a unit-Jones knot on two neighboring rational
diagonals cannot have reduced rank five and unreduced rank ten. -/
theorem rank_five_rational_width_two_excluded_of_braid_bounds (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (lo : Int)
    (narrow : ∀ q, (reducedComplex b.word).HasNonzeroClassInDegree State.bidegree q →
      lo ≤ q.2 - 2 * q.1 ∧ q.2 - 2 * q.1 ≤ lo + 2)
    (lower : -8 < writhe b.word - degreeZeroQuantumRadius b.word)
    (upper : writhe b.word + degreeZeroQuantumRadius b.word < 8) :
    ¬ ((reducedComplex b.word).HasRank 5 ∧ (unreducedComplex b.word).HasRank 10) := by
  rintro ⟨reducedRank,unreducedRank⟩
  obtain ⟨low,high⟩ := rationalCanonicalLevel_braid_bounds b knot
  rcases rank_five_rational_width_two_filtration b knot unit reducedRank unreducedRank lo narrow with
    ⟨_,positive⟩ | ⟨_,negative⟩ <;> omega

end Jones.Khovanov.RationalBarNatan
