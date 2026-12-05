import Proofs.BarNatanMarkovFiltration
import Proofs.JonesCoefficientSupport
import Proofs.JonesMarkovInvariance
import Init.Data.List.MinMaxOn

/-! Read the canonical quantum degree by minimum-gap cancellation of
a cached Bar–Natan differential. -/

namespace Jones.Khovanov.Reduction

open Pivot

namespace FiniteComplex

private def nonzeroEntry (c : FiniteComplex) (s t : c.Index) : Option (Entry c.differential) :=
  if nonzero : c.coefficient s t = true then
    some ⟨s, t, by
      have h := congrArg Prod.fst (c.degree_of_nonzero nonzero)
      change (c.degree t).1 = (c.degree s).1 + 1 at h
      intro eq
      rw [eq] at h
      omega,
      (c.coefficient_eq s t).symm.trans nonzero⟩
  else none

private def nonzeroEntries (c : FiniteComplex) : List (Entry c.differential) :=
  c.nodes.flatMap fun s => c.nodes.filterMap (c.nonzeroEntry s)

private def quantumIncrease {c : FiniteComplex} (quantum : c.Index → Int)
    (e : Entry c.differential) : Int := quantum e.target - quantum e.source

/-- Read a minimum nonzero quantum increase from the cached matrix. -/
private def minimumEntry (c : FiniteComplex) (quantum : c.Index → Int) : Option (Entry c.differential) :=
  c.nonzeroEntries.minOn? (quantumIncrease quantum)

private theorem entry_mem_of_nonzero {c : FiniteComplex} {s t : c.Index}
    (entry : c.coefficient s t = true) :
    ∃ e ∈ c.nonzeroEntries, e.source = s ∧ e.target = t := by
  have adjacent := congrArg Prod.fst (c.degree_of_nonzero entry)
  change (c.degree t).1 = (c.degree s).1 + 1 at adjacent
  have distinct : s ≠ t := fun eq => by rw [eq] at adjacent; omega
  refine ⟨⟨s, t, distinct, (c.coefficient_eq s t).symm.trans entry⟩, ?_, rfl, rfl⟩
  exact List.mem_flatMap.mpr ⟨s, c.complete s,
    List.mem_filterMap.mpr ⟨t, c.complete t, by simp [nonzeroEntry, entry]⟩⟩

private theorem differential_vanishes_of_no_entry {c : FiniteComplex} {quantum : c.Index → Int}
    (noEntry : c.minimumEntry quantum = none) : ∀ v, c.differential.d v = zero := by
  intro v
  funext t
  rw [differential_columns c.nodes c.nodup c.complete]
  have vanishes (s : c.Index) : c.differential.d (basis s) t = false := by
    apply Bool.eq_false_iff.mpr
    intro entry
    obtain ⟨e, member, _, _⟩ := entry_mem_of_nonzero ((c.coefficient_eq s t).trans entry)
    have found := List.isSome_minOn?_of_mem (f := quantumIncrease quantum) member
    change (c.minimumEntry quantum).isSome = true at found
    simp [noEntry] at found
  simp [vanishes, zero]

private theorem minimumEntry_minimal {c : FiniteComplex} {quantum : c.Index → Int}
    {e : Entry c.differential} (found : c.minimumEntry quantum = some e) {s t : c.Index}
    (entry : c.differential.d (basis s) t = true) : quantumIncrease quantum e ≤ quantum t - quantum s := by
  obtain ⟨candidate, member, source, target⟩ := entry_mem_of_nonzero ((c.coefficient_eq s t).trans entry)
  have least := List.apply_minOn_le_of_mem (f := quantumIncrease quantum) member
  change c.nonzeroEntries.minOn? (quantumIncrease quantum) = some e at found
  rw [List.minOn_eq_of_minOn?_eq_some found] at least
  simpa [quantumIncrease, source, target] using least

private theorem raises_from_minimumEntry {c : FiniteComplex} {quantum : c.Index → Int}
    {e : Entry c.differential} (found : c.minimumEntry quantum = some e) :
    RaisesFiltration quantum (quantumIncrease quantum e) c.differential := by
  intro q v above t low
  rw [differential_columns c.nodes c.nodup c.complete, ← Linearization.sum_false c.nodes]
  apply Linearization.sum_congr
  intro s _
  cases entry : c.differential.d (basis s) t with
  | false => simp
  | true =>
    have gap := minimumEntry_minimal found entry
    have lower : quantum s < q := by
      change quantum t < q + quantumIncrease quantum e at low
      omega
    simp [above s lower]

/-- Cancel minimum-increase pairs. Read the survivor's degree if there
is exactly one surviving basis index. -/
def survivingQuantumDegree (fuel : Nat) (c : FiniteComplex) (quantum : c.Index → Int) : Option Int :=
  match c.minimumEntry quantum with
  | none => if c.nodes.length = 1 then c.nodes.head?.map quantum else none
  | some e =>
    match fuel with
    | 0 => none
    | k + 1 => survivingQuantumDegree k (c.remove e) (fun a => quantum a.val)
termination_by structural fuel

/-- The survivor's degree is the threshold of the unique nonzero class. -/
theorem survivingQuantumDegree_correct (fuel : Nat) (c : FiniteComplex)
    (bound : c.nodes.length ≤ fuel) (quantum : c.Index → Int)
    (coordinate : OneCoordinate c.differential)
    {x : c.differential.Homology} (nonzero : x ≠ c.differential.zeroClass) :
    ∃ level, c.survivingQuantumDegree fuel quantum = some level ∧
      ∀ q, c.differential.classAbove quantum q x ↔ q ≤ level := by
  cases found : c.minimumEntry quantum with
  | none =>
    have vanishes := differential_vanishes_of_no_entry found
    obtain ⟨s, only⟩ := coordinate.singleton_basis c.nodes c.nodup c.complete vanishes
    refine ⟨quantum s, by simp [survivingQuantumDegree, found, only], fun q => ?_⟩
    constructor
    · rintro ⟨v, above, represents⟩
      apply Int.le_of_not_gt
      intro low
      have value : v.val = zero := by
        funext a
        have eq := List.mem_singleton.mp (only ▸ c.complete a)
        subst a
        exact above s low
      exact nonzero (represents.symm.trans (congrArg (Quotient.mk _) (Subtype.ext value)))
    · intro le
      refine Quotient.inductionOn x fun v => ⟨v, ?_, rfl⟩
      intro a low
      have eq := List.mem_singleton.mp (only ▸ c.complete a)
      subst a
      exact (Int.not_lt_of_ge le low).elim
  | some e =>
    have size := c.remove_length e
    have tight : RaisesFiltration quantum (quantumIncrease quantum e) c.differential :=
      raises_from_minimumEntry found
    have lowerNonzero : e.fromHomology x ≠ e.reduced.zeroClass := by
      intro eq
      apply nonzero
      have he := congrArg e.onHomology (eq.trans e.fromHomology_zeroClass.symm)
      exact (e.onHomology_fromHomology x).symm.trans (he.trans (e.onHomology_fromHomology _))
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨level, reduced, threshold⟩ := survivingQuantumDegree_correct k (c.remove e)
        (by omega) (fun a => quantum a.val) (coordinate.cancel e) lowerNonzero
      refine ⟨level, ?_, fun q => ?_⟩
      · rw [survivingQuantumDegree, found]
        exact reduced
      · exact (e.classAbove_cancel_iff (grade := quantum) (q := q)
          (Int.le_refl (quantumIncrease quantum e)) tight x).trans (threshold q)
termination_by fuel

end FiniteComplex

open BarNatanConjugation ConcreteCube

private def monomialEntry {n : Nat} {w : BraidWord n} (s t : State w) : Bool :=
  Linearization.sum (List.finRange w.length) fun i =>
    BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t

private theorem monomialEntry_correct {n : Nat} {w : BraidWord n} (s t : State w) :
    monomialEntry s t = (monomialComplex w).d (basis s) t := by
  change _ = Linearization.sum (states w) (fun a =>
    Linearization.sum (List.finRange w.length) fun i =>
      basis s a && BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i a t)
  change (Linearization.sum (List.finRange w.length) fun i =>
    BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i s t) = _
  rw [← Linearization.sum_delta (states w) (states_nodup w) s (mem_states s)
    (fun a => Linearization.sum (List.finRange w.length) fun i =>
      BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.deformedRule i a t)]
  apply Linearization.sum_congr
  intro a _
  rw [Linearization.sum_and_left]
  by_cases eq : s = a <;> simp [basis, eq]

/-- The reducer's grading records the homological degree. Quantum degree
is supplied separately to the minimum-gap pivot selection. -/
private def monomialMatrix (b : Braid) : FiniteComplex where
  Index := State b.word
  indexDecEq := inferInstance
  nodes := states b.word
  complete := mem_states
  nodup := states_nodup b.word
  differential := monomialComplex b.word
  degree := fun s => (s.bidegree.1, 0)
  shift := by
    intro q v support t outside
    by_cases qZero : q.2 = 0
    · have h : supportedIn (fun s => s.bidegree.1) q.1 v := by
        intro s off
        apply support s
        intro eq
        apply off
        have equality := congrArg (fun p : Int × Int => p.1) eq
        exact equality
      exact monomial_raises_homological b h t (fun eq => outside (Prod.ext eq qZero.symm))
    · have hz : v = zero := by
        funext s
        exact support s (fun eq => qZero (congrArg Prod.snd eq).symm)
      rw [hz, Complex.map_zero]
      rfl
  columns := FiniteComplex.cache (states b.word) monomialEntry
  columns_correct := fun s t =>
    (FiniteComplex.cache_correct _ _ mem_states s t).trans (monomialEntry_correct s t)

/-- Compute the canonical quantum degree using cached minimum-gap pivots. -/
def computeCanonicalLevel (b : Braid) : Option Int :=
  let c := monomialMatrix b
  c.survivingQuantumDegree c.nodes.length (fun s => s.bidegree.2)

theorem computeCanonicalLevel_correct (b : Braid) (knot : IsKnot b) :
    ∃ level, computeCanonicalLevel b = some level ∧
      ∀ q, canonicalClassAbove b q ↔ q ≤ level := by
  let c := monomialMatrix b
  let coordinate : OneCoordinate c.differential :=
    ⟨monomialCoefficient b, monomialClass b, monomialCoefficient_class b,
      monomialClass_coefficient b knot⟩
  exact c.survivingQuantumDegree_correct c.nodes.length (Nat.le_refl _)
    (fun s => s.bidegree.2) coordinate (monomialClass_nonzero b)

/-- Reduction of a candidate by any Markov move preserves the computed
canonical degree. -/
theorem computeCanonicalLevel_markov {a b : Braid} (move : MarkovEquivalent a b) (knot : IsKnot a) :
    computeCanonicalLevel a = computeCanonicalLevel b := by
  obtain ⟨left, leftComputed, leftThreshold⟩ := computeCanonicalLevel_correct a knot
  obtain ⟨right, rightComputed, rightThreshold⟩ := computeCanonicalLevel_correct b ((isKnot_markov move).mp knot)
  have cutoffs (q : Int) : q ≤ left ↔ q ≤ right :=
    (leftThreshold q).symm.trans ((canonicalClassAbove_markov move knot q).trans (rightThreshold q))
  have order := (cutoffs left).mp (Int.le_refl left)
  have reverseOrder := (cutoffs right).mpr (Int.le_refl right)
  rw [leftComputed, rightComputed, show left = right by omega]

/-- A computed nonzero canonical degree certifies a nontrivial knot. -/
theorem not_isUnknot_of_computeCanonicalLevel {b : Braid} (knot : IsKnot b) {level : Int}
    (computed : computeCanonicalLevel b = some level) (nonzero : level ≠ 0) : ¬ IsUnknot b := by
  intro unknot
  obtain ⟨actual, eq, threshold⟩ := computeCanonicalLevel_correct b knot
  have same := Option.some.inj (eq.symm.trans computed)
  subst actual
  have compare (q : Int) : q ≤ level ↔ q ≤ 0 :=
    (threshold q).symm.trans (canonicalClassAbove_of_isUnknot unknot q)
  have low := (compare level).mp (Int.le_refl _)
  have high := (compare 0).mpr (Int.le_refl _)
  omega

private def knotClosure (b : Braid) : Bool :=
  @decide (IsKnot b) (by unfold IsKnot; infer_instance)

private theorem knotClosure_eq_true_iff (b : Braid) : knotClosure b = true ↔ IsKnot b := by
  unfold knotClosure
  exact @decide_eq_true_iff (IsKnot b) (by unfold IsKnot; infer_instance)

/-- Check the two defining braid conditions before running the canonical
filtration test. A nonzero computed degree is a certificate of nontriviality. -/
def checkCanonicalCounterexample (b : Braid) : Bool :=
  if knotClosure b && CoefficientSupport.checkUnitJones b then
    (computeCanonicalLevel b).any (· != 0)
  else false

/-- A successful check certifies a counterexample in the challenge braid model. -/
theorem checkCanonicalCounterexample_sound (b : Braid)
    (accepted : checkCanonicalCounterexample b = true) :
    IsKnot b ∧ jonesCoefficient b = oneCoefficient ∧ ¬ IsUnknot b := by
  unfold checkCanonicalCounterexample at accepted
  split at accepted
  · rename_i eligible
    have ⟨knot, unit⟩ := Bool.and_eq_true_iff.mp eligible
    have knotProof := (knotClosure_eq_true_iff b).mp knot
    refine ⟨knotProof, (CoefficientSupport.checkUnitJones_eq_true_iff b).mp unit, ?_⟩
    cases value : computeCanonicalLevel b with
    | none => simp [value] at accepted
    | some level =>
      have nonzero : level ≠ 0 := by simpa [value] using accepted
      exact not_isUnknot_of_computeCanonicalLevel knotProof value nonzero
  · contradiction

/-- The complete check may be run on any Markov representative. -/
theorem checkCanonicalCounterexample_markov {a b : Braid} (move : MarkovEquivalent a b) :
    checkCanonicalCounterexample a = checkCanonicalCounterexample b := by
  have sameJones : CoefficientSupport.checkUnitJones a = CoefficientSupport.checkUnitJones b := by
    apply Bool.eq_iff_iff.mpr
    rw [CoefficientSupport.checkUnitJones_eq_true_iff, CoefficientSupport.checkUnitJones_eq_true_iff,
      jonesCoefficient_markov move]
  have sameKnot : knotClosure a = knotClosure b :=
    Bool.eq_iff_iff.mpr ((knotClosure_eq_true_iff a).trans
      ((isKnot_markov move).trans (knotClosure_eq_true_iff b).symm))
  unfold checkCanonicalCounterexample
  rw [sameKnot, sameJones]
  split
  · rename_i eligible
    have knotB := (knotClosure_eq_true_iff b).mp (Bool.and_eq_true_iff.mp eligible).1
    rw [computeCanonicalLevel_markov move ((isKnot_markov move).mpr knotB)]
  · rfl

end Jones.Khovanov.Reduction
