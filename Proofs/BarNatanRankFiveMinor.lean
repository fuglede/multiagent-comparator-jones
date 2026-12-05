import Proofs.BarNatanMarkovFiltration
import Proofs.KhovanovRankFivePivots

/-! A rank-five unit Jones obstruction from the first two filtered pivots. -/

namespace Jones.Khovanov.Reduction

open Pivot

private theorem paritySign_ne_zero (i : Int) : paritySign i ≠ 0 := by
  unfold paritySign
  split <;> decide

private theorem source_contrib (p : QuantumPair) : p.eulerContribution p.source.2 = paritySign p.source.1 := by
  have notTarget : p.target.2 ≠ p.source.2 := by have rise := p.quantumRise; omega
  simp [QuantumPair.eulerContribution, notTarget]

private theorem target_contrib (p : QuantumPair) : p.eulerContribution p.target.2 = -paritySign p.source.1 := by
  have notSource : p.source.2 ≠ p.target.2 := by have rise := p.quantumRise; omega
  simp [QuantumPair.eulerContribution, notSource]

private theorem contrib_before (p : QuantumPair) {j : Int} (h : j < p.source.2) : p.eulerContribution j = 0 := by
  have rise := p.quantumRise
  simp [QuantumPair.eulerContribution, show p.source.2 ≠ j by omega, show p.target.2 ≠ j by omega]

private theorem contrib_after (p : QuantumPair) {j : Int} (h : p.target.2 < j) : p.eulerContribution j = 0 := by
  have rise := p.quantumRise
  simp [QuantumPair.eulerContribution, show p.source.2 ≠ j by omega, show p.target.2 ≠ j by omega]

/-- Two quantum-raising pairs cancel their Euler contributions only if
they share both quantum endpoints. -/
theorem two_pairs_same_quantum_endpoints (p r : QuantumPair)
    (balance : ∀ q, p.eulerContribution q + r.eulerContribution q = 0) :
    p.source.2 = r.source.2 ∧ p.target.2 = r.target.2 := by
  have before (a b : QuantumPair) (bal : ∀ q, a.eulerContribution q + b.eulerContribution q = 0)
      (strict : a.source.2 < b.source.2) : False := by
    have h := bal a.source.2
    rw [source_contrib, contrib_before b strict, Int.add_zero] at h
    exact paritySign_ne_zero _ h
  have after (a b : QuantumPair) (bal : ∀ q, a.eulerContribution q + b.eulerContribution q = 0)
      (strict : b.target.2 < a.target.2) : False := by
    have h := bal a.target.2
    rw [target_contrib, contrib_after b strict, Int.add_zero] at h
    exact paritySign_ne_zero a.source.1 (by omega)
  have swapped (q : Int) := (Int.add_comm _ _).trans (balance q)
  exact ⟨Int.le_antisymm (Int.le_of_not_gt (before r p swapped)) (Int.le_of_not_gt (before p r balance)),
    Int.le_antisymm (Int.le_of_not_gt (after p r balance)) (Int.le_of_not_gt (after r p swapped))⟩

private abbrev terminal (b : Braid) := (braidNormalForm b).terminal
private abbrev transferred (b : Braid) := (braidFilteredModel b).transferred

private def interval {α : Type} [DecidableEq α] (grade : α → Int × Int) {d : Complex α} (e : Entry d) : Int × Int :=
  ((grade e.source).2, (grade e.target).2)

/-- The quantum intervals of the first two minimum-increase pivots, when
the transferred differential admits both. -/
def selectedPivotIntervals (b : Braid) : Option ((Int × Int) × (Int × Int)) := do
  let c := terminal b
  let e ← minimumEntry c.nodes (transferred b) (fun a => (c.degree a).2)
  let f ← minimumEntry (e.remaining c.nodes) e.reduced (fun a : e.Surviving => (c.degree a.val).2)
  return (interval c.degree e, interval (fun a : e.Surviving => c.degree a.val) f)

/-- At rank five and filtration level zero, the selected pivots of a
unit-Jones knot occupy the same interval and exhibit an invertible
two-by-two minor of the transferred differential at its minimum increase. -/
theorem rank_five_unit_zero_pivot_minor (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    (above : canonicalClassAbove b 0) (below : ¬canonicalClassAbove b 1) :
    ∃ (e : Entry (transferred b)) (f : Entry e.reduced),
      selectedPivotIntervals b = some (interval (terminal b).degree e, interval (terminal b).degree e) ∧
      ((terminal b).degree e.source).2 = ((terminal b).degree f.source.val).2 ∧
      ((terminal b).degree e.target).2 = ((terminal b).degree f.target.val).2 ∧
      differentialMinor (transferred b) e.source f.source.val e.target f.target.val = true ∧
      (∀ s t, (transferred b).d (basis s) t = true →
        ((terminal b).degree e.target).2 - ((terminal b).degree e.source).2 ≤
          ((terminal b).degree t).2 - ((terminal b).degree s).2) := by
  let c := terminal b
  let m := braidFilteredModel b
  have len : c.nodes.length = 5 := by simpa [homologyDegrees, FiniteComplex.degreeTable, c] using rank
  obtain ⟨e,f,q,first,second,table,threshold⟩ :=
    rank_five_selected_pivots c.nodes c.nodup c.complete len c.degree (transferredOneCoordinate b knot)
      m.homologicalShift m.raises (transferredClass_nonzero b) (transferredClass_in_degree_zero b knot true)
  have levels (r : Int) : canonicalClassAbove b r ↔ r ≤ q :=
    m.classAbove_iff.trans (threshold r)
  have qZero : q = 0 := by
    have low := (levels 0).mp above
    have high : ¬ 1 ≤ q := fun h => below ((levels 1).mpr h)
    omega
  let p : QuantumPair := ⟨c.degree e.source, c.degree e.target,
    degree_nonzero m.homologicalShift e.nonzero, by
      have h := gap_nonzero m.raises e.nonzero
      change 2 ≤ (c.degree e.target).2 - (c.degree e.source).2 at h
      omega⟩
  have rises : RaisesFiltration (fun a : e.Surviving => (c.degree a.val).2)
      ((c.degree e.target).2 - (c.degree e.source).2) e.reduced :=
    selected_reduced_raises c.nodup c.complete m.homologicalShift first
  let r : QuantumPair := ⟨c.degree f.source.val, c.degree f.target.val,
    degree_nonzero (e.reduced_raises_degree p.adjacent m.homologicalShift) f.nonzero, by
      have h := gap_nonzero rises f.nonzero
      have hp := p.quantumRise
      change (c.degree e.source).2 + 2 ≤ (c.degree e.target).2 at hp
      change (c.degree e.target).2 - (c.degree e.source).2 ≤
        (c.degree f.target.val).2 - (c.degree f.source.val).2 at h
      omega⟩
  have perm : (homologyDegrees b).Perm ((0,0) :: [p,r].flatMap QuantumPair.degrees) := by
    rw [qZero] at table
    exact table
  have cancel (k : Int) : p.eulerContribution k + r.eulerContribution k = 0 := by
    have eq := unit_jones_pairing_balance b unit perm k
    have rhs : oneCoefficient k - (if (0 : Int) = k then 1 else 0) = 0 := by
      simp [oneCoefficient, eq_comm]
    rw [rhs] at eq
    simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] using eq
  have same := two_pairs_same_quantum_endpoints p r cancel
  refine ⟨e,f,?_,same.1,same.2,e.pivot_minor f, ?_⟩
  · have eq : interval (fun a : e.Surviving => c.degree a.val) f = interval c.degree e :=
      Prod.ext same.1.symm same.2.symm
    unfold selectedPivotIntervals
    change (do
      let e ← minimumEntry c.nodes (transferred b) (fun a => (c.degree a).2)
      let f ← minimumEntry (e.remaining c.nodes) e.reduced (fun a : e.Surviving => (c.degree a.val).2)
      return (interval c.degree e, interval (fun a : e.Surviving => c.degree a.val) f)) = _
    rw [first]
    change (do
      let f ← minimumEntry (e.remaining c.nodes) e.reduced (fun a : e.Surviving => (c.degree a.val).2)
      return (interval c.degree e, interval (fun a : e.Surviving => c.degree a.val) f)) = _
    rw [second]
    exact congrArg (fun z => some (interval c.degree e,z)) eq
  · intro s t present
    exact minimumEntry_bound c.complete first _ m.homologicalShift present

/-- Distinct intervals for the first two pivots certify that a rank-five
unit-Jones knot has nonzero canonical filtration level. -/
theorem rank_five_unit_nonzero_of_distinct_intervals (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    {a c : Int × Int} (result : selectedPivotIntervals b = some (a,c)) (distinct : a ≠ c) :
    ¬(canonicalClassAbove b 0 ∧ ¬canonicalClassAbove b 1) := by
  rintro ⟨above,below⟩
  obtain ⟨e,_,h,_,_,_,_⟩ := rank_five_unit_zero_pivot_minor b knot unit rank above below
  have eq := Option.some.inj (result.symm.trans h)
  exact distinct ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)

/-- In particular, different selected intervals certify nontriviality. -/
theorem not_isUnknot_of_rank_five_distinct_intervals (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (rank : (homologyDegrees b).length = 5)
    {a c : Int × Int} (result : selectedPivotIntervals b = some (a,c)) (distinct : a ≠ c) :
    ¬ IsUnknot b := by
  intro h
  apply rank_five_unit_nonzero_of_distinct_intervals b knot unit rank result distinct
  exact ⟨(canonicalClassAbove_of_isUnknot h 0).mpr (Int.le_refl 0),
    fun above => by have hq := (canonicalClassAbove_of_isUnknot h 1).mp above; omega⟩

end Jones.Khovanov.Reduction
