import Proofs.BarNatanMarkovFiltration
import Proofs.ClosurePermutation
import Proofs.JonesCoefficientSupport

/-!
# A nontriviality certificate from ordinary Khovanov cutoffs

At a homological degree, the signed prefix determines how many
generators can be targets of filtered cancellation pairs. The
remaining upper-quantum generators must have partners at the next
homological degree and at quantum degree at least two higher.
-/

namespace Jones.Khovanov.Reduction

open Pivot

private def signedDegree (i : Int) (g : Int × Int) : Int :=
  if g.1 ≤ i then paritySign (i-g.1) else 0

private def upperDegree (i q : Int) (g : Int × Int) : Int :=
  if g.1 = i ∧ q ≤ g.2 then 1 else 0

/-- The alternating sum of ranks through homological degree `i`, with
sign positive at the endpoint. -/
def homologicalPrefix (basis : List (Int × Int)) (i : Int) : Int :=
  (basis.map (signedDegree i)).sum

/-- The rank in homological degree `i` and quantum degrees at least `q`. -/
def upperQuantumRank (basis : List (Int × Int)) (i q : Int) : Int :=
  (basis.map (upperDegree i q)).sum

private theorem sum_perm {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap i j tail => simp [Int.add_comm i j, ← Int.add_assoc]
  | trans _ _ left right => exact left.trans right

private theorem prefix_perm {xs ys : List (Int × Int)} (h : xs.Perm ys) (i : Int) :
    homologicalPrefix xs i = homologicalPrefix ys i := sum_perm (h.map _)

private theorem upper_perm {xs ys : List (Int × Int)} (h : xs.Perm ys) (i q : Int) :
    upperQuantumRank xs i q = upperQuantumRank ys i q := sum_perm (h.map _)

private theorem paritySign_pred (i : Int) : paritySign (i-1) = -paritySign i := by
  unfold paritySign
  split <;> split <;> omega

private theorem pair_prefix (p : QuantumPair) (i : Int) :
    signedDegree i p.source + signedDegree i p.target =
      if p.source.1 = i then 1 else 0 := by
  have h := p.adjacent
  rcases Int.lt_trichotomy i p.source.1 with before | equal | after
  · have hs : ¬ p.source.1 ≤ i := by omega
    have ht : ¬ p.target.1 ≤ i := by omega
    simp [signedDegree,hs,ht,show p.source.1 ≠ i by omega]
  · have ht : ¬ p.target.1 ≤ p.source.1 := by omega
    simp [signedDegree,equal,ht,paritySign]
  · have hs : p.source.1 ≤ i := by omega
    have ht : p.target.1 ≤ i := by omega
    have shift : i-p.target.1 = (i-p.source.1)-1 := by omega
    simp [signedDegree,hs,ht,show p.source.1 ≠ i by omega,shift,paritySign_pred]
    omega

/-- The homological prefix of the paired basis counts the pairs
sourced at the endpoint of the prefix. -/
theorem homologicalPrefix_pairs (pairs : List QuantumPair) (i : Int) :
    homologicalPrefix (pairs.flatMap QuantumPair.degrees) i =
      (pairs.countP fun p => p.source.1 == i : Int) := by
  induction pairs with
  | nil => rfl
  | cons p tail ih =>
    change (signedDegree i p.source + (signedDegree i p.target +
      homologicalPrefix (tail.flatMap QuantumPair.degrees) i)) = _
    rw [← Int.add_assoc,pair_prefix,ih,List.countP_cons]
    by_cases h : p.source.1 = i <;> simp [h] <;> omega

private theorem pair_bound (p : QuantumPair) (i q : Int) :
    upperDegree i q p.source + upperDegree i q p.target ≤
      (signedDegree (i-1) p.source + signedDegree (i-1) p.target) +
        (upperDegree (i+1) (q+2) p.source + upperDegree (i+1) (q+2) p.target) := by
  rw [pair_prefix]
  have adj := p.adjacent
  have rise := p.quantumRise
  by_cases source : p.source.1 = i ∧ q ≤ p.source.2
  · have target : p.target.1 = i+1 ∧ q+2 ≤ p.target.2 := ⟨by omega,by omega⟩
    have ne : ¬ (p.target.1 = i ∧ q ≤ p.target.2) := by omega
    have ne' : ¬ (p.source.1 = i+1 ∧ q+2 ≤ p.source.2) := by omega
    have ne'' : p.source.1 ≠ i-1 := by omega
    simp only [upperDegree,ite_eq_left source,ite_eq_left target,
      ite_eq_right ne,ite_eq_right ne',ite_eq_right ne'']
    decide
  · by_cases target : p.target.1 = i ∧ q ≤ p.target.2
    · have eq : p.source.1 = i-1 := by omega
      have ne : ¬ (p.source.1 = i+1 ∧ q+2 ≤ p.source.2) := by omega
      have ne' : ¬ (p.target.1 = i+1 ∧ q+2 ≤ p.target.2) := by omega
      simp only [upperDegree,ite_eq_right source,ite_eq_left target,ite_eq_left eq,
        ite_eq_right ne,ite_eq_right ne']
      decide
    · simp [upperDegree,source,target]
      split <;> split <;> split <;> omega

private theorem paired_upper_bound (pairs : List QuantumPair) (i q : Int) :
    upperQuantumRank (pairs.flatMap QuantumPair.degrees) i q ≤
      homologicalPrefix (pairs.flatMap QuantumPair.degrees) (i-1) +
        upperQuantumRank (pairs.flatMap QuantumPair.degrees) (i+1) (q+2) := by
  induction pairs with
  | nil => simp [upperQuantumRank,homologicalPrefix]
  | cons p tail ih =>
    have h := pair_bound p i q
    change upperDegree i q p.source +
      (upperDegree i q p.target + upperQuantumRank (tail.flatMap QuantumPair.degrees) i q) ≤
      (signedDegree (i-1) p.source +
        (signedDegree (i-1) p.target + homologicalPrefix (tail.flatMap QuantumPair.degrees) (i-1))) +
      (upperDegree (i+1) (q+2) p.source +
        (upperDegree (i+1) (q+2) p.target +
          upperQuantumRank (tail.flatMap QuantumPair.degrees) (i+1) (q+2)))
    omega

/-- Test the inequality required by a choice of surviving quantum degree. -/
def violatesPairingCutoff (basis : List (Int × Int)) (survivor i q : Int) : Bool :=
  decide (homologicalPrefix basis (i-1) - signedDegree (i-1) (0,survivor) +
      (upperQuantumRank basis (i+1) (q+2) - upperDegree (i+1) (q+2) (0,survivor)) <
    upperQuantumRank basis i q - upperDegree i q (0,survivor))

/-- An actual degree pairing never violates the cutoff inequality. -/
theorem violatesPairingCutoff_eq_false {basis : List (Int × Int)}
    {pairs : List QuantumPair} {survivor : Int}
    (shape : basis.Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) (i q : Int) :
    violatesPairingCutoff basis survivor i q = false := by
  have prefixEq := prefix_perm shape (i-1)
  have boundHere := upper_perm shape i q
  have boundNext := upper_perm shape (i+1) (q+2)
  change homologicalPrefix basis (i-1) = signedDegree (i-1) (0,survivor) +
    homologicalPrefix (pairs.flatMap QuantumPair.degrees) (i-1) at prefixEq
  change upperQuantumRank basis i q = upperDegree i q (0,survivor) +
    upperQuantumRank (pairs.flatMap QuantumPair.degrees) i q at boundHere
  change upperQuantumRank basis (i+1) (q+2) = upperDegree (i+1) (q+2) (0,survivor) +
    upperQuantumRank (pairs.flatMap QuantumPair.degrees) (i+1) (q+2) at boundNext
  have bound := paired_upper_bound pairs i q
  unfold violatesPairingCutoff
  simp only [decide_eq_false_iff_not]
  omega

private def cutoffQuanta (basis : List (Int × Int)) : List Int :=
  ((basis.map Prod.snd) ++ (basis.map fun (g : Int × Int) => g.2-2)).eraseDups

/-- Test the possible cutoff changes for a proposed survivor in a finite
ordinary homology basis. -/
def failsPairingCutoff (basis : List (Int × Int)) (survivor : Int) : Bool :=
  !(decide ((0,survivor) ∈ basis)) ||
    (basis.map Prod.fst).eraseDups.any fun i =>
      (cutoffQuanta basis).any fun q => violatesPairingCutoff basis survivor i q

private theorem failsPairingCutoff_eq_false {basis : List (Int × Int)}
    {pairs : List QuantumPair} {survivor : Int}
    (shape : basis.Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees)) :
    failsPairingCutoff basis survivor = false := by
  have present : (0,survivor) ∈ basis := shape.mem_iff.mpr (by simp)
  unfold failsPairingCutoff
  simp [present, violatesPairingCutoff_eq_false shape]

private theorem survivor_mem_of_failsPairingCutoff_eq_false {basis : List (Int × Int)}
    {survivor : Int} (passes : failsPairingCutoff basis survivor = false) :
    (0,survivor) ∈ basis := by
  by_cases present : (0,survivor) ∈ basis
  · exact present
  · simp [failsPairingCutoff,present] at passes

/-- The ordinary homology cutoff can exclude any proposed value of the
canonical filtration level. -/
theorem excludes_canonicalLevel_of_failsPairingCutoff (b : Braid) (knot : IsKnot b)
    (survivor : Int) (failure : failsPairingCutoff (homologyDegrees b) survivor = true) :
    ¬ (canonicalClassAbove b survivor ∧ ¬ canonicalClassAbove b (survivor+1)) := by
  rintro ⟨above,notHigher⟩
  obtain ⟨level,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  have lower := (filtration survivor).mp above
  have upper : ¬ survivor+1 ≤ level := fun higher => notHigher ((filtration _).mpr higher)
  have eq : level = survivor := by omega
  subst level
  rw [failsPairingCutoff_eq_false shape] at failure
  contradiction

/-- A successful cutoff search gives a checked certificate of
nontriviality using only the ordinary reduced homology degrees. -/
theorem not_isUnknot_of_failsPairingCutoff (b : Braid)
    (failure : failsPairingCutoff (homologyDegrees b) 0 = true) : ¬ IsUnknot b := by
  intro trivial
  have knot := (isKnot_markov trivial).mpr unknot_isKnot
  have above := canonicalClassAbove_of_isUnknot trivial 0
  have higher := canonicalClassAbove_of_isUnknot trivial 1
  exact excludes_canonicalLevel_of_failsPairingCutoff b knot 0 failure
    ⟨above.mpr (Int.le_refl 0), fun h => by have hi := higher.mp h; omega⟩

private theorem upperQuantumRank_eq_zero_of_no_degree (basis : List (Int × Int)) (i q : Int)
    (none : ∀ g ∈ basis, ¬ (g.1 = i ∧ q ≤ g.2)) : upperQuantumRank basis i q = 0 := by
  induction basis with
  | nil => rfl
  | cons g basis ih =>
    change upperDegree i q g + upperQuantumRank basis i q = 0
    rw [ih (fun h hh => none h (by simp [hh]))]
    simp [upperDegree,none g (by simp)]

private theorem upperDegree_nonneg (i q : Int) (g : Int × Int) : 0 ≤ upperDegree i q g := by
  unfold upperDegree
  split <;> omega

private theorem upperQuantumRank_nonneg (basis : List (Int × Int)) (i q : Int) :
    0 ≤ upperQuantumRank basis i q := by
  induction basis with
  | nil => exact Int.le_refl 0
  | cons g basis ih =>
    change 0 ≤ upperDegree i q g + upperQuantumRank basis i q
    exact Int.add_nonneg (upperDegree_nonneg i q g) ih

private theorem upperDegree_le_rank (basis : List (Int × Int)) (i q : Int)
    {g : Int × Int} (member : g ∈ basis) : upperDegree i q g ≤ upperQuantumRank basis i q := by
  induction basis with
  | nil => simp at member
  | cons h tail ih =>
    change upperDegree i q g ≤ upperDegree i q h + upperQuantumRank tail i q
    rcases List.mem_cons.mp member with rfl | inTail
    · have hTail := upperQuantumRank_nonneg tail i q
      omega
    · have inTail := ih inTail
      have hHead := upperDegree_nonneg i q h
      omega

/-! ## When the inequalities suffice for a pairing -/

private theorem prefix_eq_zero_below (basis : List (Int × Int)) (i : Int)
    (below : ∀ g ∈ basis, i < g.1) : homologicalPrefix basis i = 0 := by
  induction basis with
  | nil => rfl
  | cons g basis ih =>
    change signedDegree i g + homologicalPrefix basis i = 0
    rw [ih (fun h hh => below h (by simp [hh]))]
    simp [signedDegree, show ¬ g.1 ≤ i from fun h => by have hg := below g (by simp); omega]

private theorem prefix_nonneg_at_minimum (basis : List (Int × Int)) (i : Int)
    (minimum : ∀ g ∈ basis, i ≤ g.1) : 0 ≤ homologicalPrefix basis i := by
  induction basis with
  | nil => exact Int.le_refl 0
  | cons g basis ih =>
    change 0 ≤ signedDegree i g + homologicalPrefix basis i
    have head := minimum g (by simp)
    have tail := ih (fun h hh => minimum h (by simp [hh]))
    by_cases atEndpoint : g.1 = i
    · simp [signedDegree, atEndpoint, paritySign]
      omega
    · simp [signedDegree, show ¬ g.1 ≤ i by omega, tail]

private theorem exists_minimum_homological_degree {basis : List (Int × Int)}
    (nonempty : basis ≠ []) : ∃ g ∈ basis, ∀ h ∈ basis, g.1 ≤ h.1 := by
  have nonemptyMap : basis.map Prod.fst ≠ [] := by simpa using nonempty
  cases found : (basis.map Prod.fst).min? with
  | none => exact (nonemptyMap (List.min?_eq_none_iff.mp found)).elim
  | some grade =>
    obtain ⟨gradeIn, least⟩ := List.min?_eq_some_iff.mp found
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp gradeIn
    exact ⟨g,hg,fun h hh => least h.1 (List.mem_map_of_mem hh)⟩

private theorem exists_maximum_quantum_at {basis : List (Int × Int)} {i : Int}
    (present : ∃ g ∈ basis, g.1 = i) :
    ∃ g ∈ basis, g.1 = i ∧ ∀ h ∈ basis, h.1 = i → h.2 ≤ g.2 := by
  let column := (basis.filter fun g => decide (g.1 = i)).map Prod.snd
  obtain ⟨g,hg,hi⟩ := present
  have marker : g.2 ∈ column := List.mem_map_of_mem (List.mem_filter.mpr ⟨hg,decide_eq_true hi⟩)
  have hasMax := List.isSome_max?_of_mem marker
  cases found : column.max? with
  | none => simp [found] at hasMax
  | some max =>
    obtain ⟨maxIn,largest⟩ := List.max?_eq_some_iff.mp found
    obtain ⟨pick,pickIn,rfl⟩ := List.mem_map.mp maxIn
    obtain ⟨inBasis,inColumn⟩ := List.mem_filter.mp pickIn
    exact ⟨pick,inBasis,of_decide_eq_true inColumn,fun h hh same =>
      largest h.2 (List.mem_map_of_mem (List.mem_filter.mpr ⟨hh,decide_eq_true same⟩))⟩

private theorem cutoff_preserved_by_highest_pair {basis rest : List (Int × Int)}
    {p : QuantumPair} (shape : basis.Perm (p.source :: p.target :: rest))
    (minimum : ∀ g ∈ basis, p.source.1 ≤ g.1)
    (sourceMax : ∀ g ∈ basis, g.1 = p.source.1 → g.2 ≤ p.source.2)
    (targetMax : ∀ g ∈ basis, g.1 = p.target.1 → g.2 ≤ p.target.2)
    (prefixNonnegative : ∀ i, 0 ≤ homologicalPrefix basis i)
    (bound : ∀ i q, upperQuantumRank basis i q ≤
      homologicalPrefix basis (i-1) + upperQuantumRank basis (i+1) (q+2)) :
    (∀ i, 0 ≤ homologicalPrefix rest i) ∧
    ∀ i q, upperQuantumRank rest i q ≤
      homologicalPrefix rest (i-1) + upperQuantumRank rest (i+1) (q+2) := by
  have inBasis {g} (mem : g ∈ rest) : g ∈ basis := shape.mem_iff.mpr (by simp [mem])
  have prefixChange (i : Int) : homologicalPrefix basis i =
      (if p.source.1 = i then 1 else 0) + homologicalPrefix rest i := by
    rw [prefix_perm shape]
    change signedDegree i p.source + (signedDegree i p.target + homologicalPrefix rest i) = _
    rw [← Int.add_assoc, pair_prefix]
  have rankChange (i q : Int) : upperQuantumRank basis i q =
      upperDegree i q p.source + upperDegree i q p.target + upperQuantumRank rest i q := by
    rw [upper_perm shape]
    change upperDegree i q p.source + (upperDegree i q p.target + upperQuantumRank rest i q) = _
    rw [Int.add_assoc]
  have newPrefix (i : Int) : 0 ≤ homologicalPrefix rest i := by
    by_cases atSource : p.source.1 = i
    · apply prefix_nonneg_at_minimum
      intro g hg
      exact atSource ▸ minimum g (inBasis hg)
    · have eq := prefixChange i
      simp [atSource] at eq
      rw [← eq]
      exact prefixNonnegative i
  refine ⟨newPrefix,fun i q => ?_⟩
  have adj := p.adjacent
  have old := bound i q
  rw [prefixChange, rankChange i, rankChange (i+1)] at old
  have rankNonneg := upperQuantumRank_nonneg rest (i+1) (q+2)
  have prefixNonneg := newPrefix (i-1)
  have noGrade (none : ∀ g ∈ rest, ¬ (g.1 = i ∧ q ≤ g.2)) :
      upperQuantumRank rest i q ≤ homologicalPrefix rest (i-1) +
        upperQuantumRank rest (i+1) (q+2) := by
    rw [upperQuantumRank_eq_zero_of_no_degree rest i q none]
    omega
  rcases Int.lt_trichotomy i p.source.1 with before | first | after
  · exact noGrade (fun g hg h => by have min := minimum g (inBasis hg); omega)
  · subst i
    by_cases low : q ≤ p.source.2
    · simp [upperDegree, low, adj] at old
      split at old <;> omega
    · exact noGrade (fun g hg h => by
        have high := sourceMax g (inBasis hg) h.1
        omega)
  · by_cases second : i = p.target.1
    · subst i
      by_cases low : q ≤ p.target.2
      · simp [upperDegree, low, adj] at old ⊢
        omega
      · exact noGrade (fun g hg h => by
          have high := targetMax g (inBasis hg) h.1
          omega)
    · simp [upperDegree, show p.source.1 ≠ i by omega, Ne.symm second,
        show p.source.1 ≠ i-1 by omega, show p.source.1 ≠ i+1 by omega,
        show p.target.1 ≠ i+1 by omega] at old
      exact old

private theorem pairing_of_prefix_and_cutoff (basis : List (Int × Int))
    (prefixNonnegative : ∀ i, 0 ≤ homologicalPrefix basis i)
    (bound : ∀ i q, upperQuantumRank basis i q ≤
      homologicalPrefix basis (i-1) + upperQuantumRank basis (i+1) (q+2)) :
    ∃ pairs : List QuantumPair, basis.Perm (pairs.flatMap QuantumPair.degrees) := by
  by_cases empty : basis = []
  · subst basis
    exact ⟨[], .nil⟩
  obtain ⟨minimum,inBasis,bottom⟩ := exists_minimum_homological_degree empty
  obtain ⟨source,sourceIn,sourceGrade,sourceMax⟩ :=
    exists_maximum_quantum_at ⟨minimum,inBasis,rfl⟩
  have below := prefix_eq_zero_below basis (source.1-1) (fun g hg => by
    have lo := bottom g hg
    omega)
  have positive : 1 ≤ upperQuantumRank basis source.1 source.2 := by
    simpa [upperDegree] using upperDegree_le_rank basis source.1 source.2 sourceIn
  have nextRank := bound source.1 source.2
  rw [below, Int.zero_add] at nextRank
  have partner : ∃ g ∈ basis, g.1 = source.1+1 ∧ source.2+2 ≤ g.2 := by
    apply Classical.byContradiction
    intro none
    have zero := upperQuantumRank_eq_zero_of_no_degree basis (source.1+1) (source.2+2)
      (fun g hg h => none ⟨g,hg,h⟩)
    omega
  obtain ⟨witness, hw, hGrade, hRise⟩ := partner
  obtain ⟨target,targetIn,targetGrade,targetMax⟩ := exists_maximum_quantum_at ⟨witness,hw,hGrade⟩
  let p : QuantumPair := ⟨source,target,targetGrade,
    Int.le_trans hRise (targetMax witness hw hGrade)⟩
  have sourceNe : source ≠ target := fun h => by have eq := congrArg Prod.fst h; omega
  have targetStillIn : target ∈ basis.erase source := (List.mem_erase_of_ne (Ne.symm sourceNe)).2 targetIn
  let rest := (basis.erase source).erase target
  have shape : basis.Perm (p.source :: p.target :: rest) :=
    (List.perm_cons_erase sourceIn).trans ((List.perm_cons_erase targetStillIn).cons source)
  have ⟨newPrefix,newBound⟩ := cutoff_preserved_by_highest_pair shape
    (fun g hg => sourceGrade ▸ bottom g hg)
    (fun g hg eq => sourceMax g hg (eq.trans sourceGrade))
    (fun g hg eq => targetMax g hg (eq.trans targetGrade)) prefixNonnegative bound
  obtain ⟨pairs,remainder⟩ := pairing_of_prefix_and_cutoff rest newPrefix newBound
  exact ⟨p :: pairs, shape.trans ((remainder.cons p.target).cons p.source)⟩
termination_by basis.length
decreasing_by
  change rest.length < basis.length
  have exactLength : basis.length = rest.length + 2 := by simpa using shape.length_eq
  omega

private theorem bounded_quantum_degrees (basis : List (Int × Int)) :
    ∃ bound : Int, ∀ g ∈ basis, g.2 < bound := by
  induction basis with
  | nil => exact ⟨0, by simp⟩
  | cons g basis ih =>
    obtain ⟨bound, allBelow⟩ := ih
    refine ⟨max (g.2+1) bound, fun h hh => ?_⟩
    rcases List.mem_cons.mp hh with head | inTail
    · subst h
      have hmax := Int.le_max_left (g.2+1) bound
      omega
    · exact Int.lt_of_lt_of_le (allBelow h inTail) (Int.le_max_right (g.2+1) bound)

/-- The upper-quantum inequalities characterize which finite bidegree
tables can be partitioned into adjacent, quantum-raising pairs. -/
theorem exists_pairing_iff_cutoff (basis : List (Int × Int)) :
    (∃ pairs : List QuantumPair, basis.Perm (pairs.flatMap QuantumPair.degrees)) ↔
      ∀ i q, upperQuantumRank basis i q ≤
        homologicalPrefix basis (i-1) + upperQuantumRank basis (i+1) (q+2) := by
  refine ⟨fun ⟨pairs,shape⟩ i q => ?_, fun bounds => ?_⟩
  · rw [upper_perm shape i, prefix_perm shape, upper_perm shape (i+1)]
    exact paired_upper_bound pairs i q
  · obtain ⟨bound,allBelow⟩ := bounded_quantum_degrees basis
    have nonnegative (i : Int) : 0 ≤ homologicalPrefix basis i := by
      have noAbove (h q : Int) (hq : bound ≤ q) : upperQuantumRank basis h q = 0 :=
        upperQuantumRank_eq_zero_of_no_degree basis h q (fun g hg degree => by
          have above := degree.2
          have below := allBelow g hg
          omega)
      have high := bounds (i+1) bound
      rw [noAbove _ _ (Int.le_refl _), noAbove _ _ (by omega)] at high
      simpa using high
    exact pairing_of_prefix_and_cutoff basis nonnegative bounds

private theorem cutoffs_contain (basis : List (Int × Int)) {g : Int × Int} (member : g ∈ basis) :
    g.2 ∈ cutoffQuanta basis ∧ g.2-2 ∈ cutoffQuanta basis := by
  simp only [cutoffQuanta,List.mem_eraseDups,List.mem_append]
  exact ⟨.inl (List.mem_map_of_mem member), .inr
    (List.mem_map_of_mem (f := fun (h : Int × Int) => h.2-2) member)⟩

/-! ## The finite scan and its survivor bounds -/

/-- On a knot, the finite cutoff search finds every violation of the
unbounded integer cutoff inequality for a proposed surviving degree. -/
theorem failsPairingCutoff_of_violation (b : Braid) (knot : IsKnot b) (survivor i q : Int)
    (violation : violatesPairingCutoff (homologyDegrees b) survivor i q = true) :
    failsPairingCutoff (homologyDegrees b) survivor = true := by
  let basis := homologyDegrees b
  change violatesPairingCutoff basis survivor i q = true at violation
  change failsPairingCutoff basis survivor = true
  by_cases present : (0,survivor) ∈ basis
  · obtain ⟨s,pairs,shape,_⟩ := homology_degree_pairing b knot
    change basis.Perm ((0,s) :: pairs.flatMap QuantumPair.degrees) at shape
    have prefixNonneg : 0 ≤ homologicalPrefix basis (i-1) - signedDegree (i-1) (0,survivor) := by
      rw [prefix_perm shape]
      change 0 ≤ signedDegree (i-1) (0,survivor) +
        homologicalPrefix (pairs.flatMap QuantumPair.degrees) (i-1) -
        signedDegree (i-1) (0,survivor)
      rw [homologicalPrefix_pairs]
      omega
    have highNonneg := upperDegree_le_rank basis (i+1) (q+2) present
    have expectedNonneg := upperDegree_nonneg i q (0,survivor)
    have original := of_decide_eq_true violation
    have positive : 0 < upperQuantumRank basis i q := by omega
    have someWeight : ∃ g ∈ basis, g.1 = i ∧ q ≤ g.2 := by
      apply Classical.byContradiction
      intro noWeight
      have empty := upperQuantumRank_eq_zero_of_no_degree basis i q
        (fun g hg h => noWeight ⟨g,hg,h⟩)
      omega
    obtain ⟨g,hg,hi,hq⟩ := someWeight
    let active := (cutoffQuanta basis).filter (fun k => decide (q ≤ k))
    have activeNonempty : g.2 ∈ active :=
      List.mem_filter.mpr ⟨(cutoffs_contain basis hg).1,decide_eq_true hq⟩
    have hasMin := List.isSome_min?_of_mem activeNonempty
    cases found : active.min? with
    | none => simp [found] at hasMin
    | some k =>
      obtain ⟨leastMember,least⟩ := List.min?_eq_some_iff.mp found
      obtain ⟨available,above⟩ := List.mem_filter.mp leastMember
      have same (a : Int) (ha : a ∈ cutoffQuanta basis) : q ≤ a ↔ k ≤ a :=
        ⟨fun h => least a (List.mem_filter.mpr ⟨ha,decide_eq_true h⟩),
         fun h => Int.le_trans (of_decide_eq_true above) h⟩
      have sameAt (a : Int × Int) (ha : a ∈ basis) : upperDegree i q a = upperDegree i k a := by
        simp only [upperDegree,same _ (cutoffs_contain basis ha).1]
      have sameNext (a : Int × Int) (ha : a ∈ basis) :
          upperDegree (i+1) (q+2) a = upperDegree (i+1) (k+2) a := by
        have h : q+2 ≤ a.2 ↔ k+2 ≤ a.2 := by
          have hk := same _ (cutoffs_contain basis ha).2
          omega
        simp only [upperDegree,h]
      have sumsAt : upperQuantumRank basis i q = upperQuantumRank basis i k :=
        congrArg List.sum (List.map_congr_left sameAt)
      have sumsNext : upperQuantumRank basis (i+1) (q+2) = upperQuantumRank basis (i+1) (k+2) :=
        congrArg List.sum (List.map_congr_left sameNext)
      have newHit : violatesPairingCutoff basis survivor i k = true := by
        unfold violatesPairingCutoff at violation ⊢
        rwa [sumsAt,sumsNext,sameAt (0,survivor) present,sameNext (0,survivor) present] at violation
      apply Bool.or_eq_true_iff.mpr
      refine Or.inr (List.any_eq_true.mpr ⟨i, ?_, List.any_eq_true.mpr ⟨k,available,newHit⟩⟩)
      exact List.mem_eraseDups.mpr (hi ▸ List.mem_map_of_mem (f := Prod.fst) hg)
  · simp [failsPairingCutoff,present]

/-- On a knot, the finite cutoff test passes precisely when the ordinary
degrees admit a pairing with the proposed survivor. The converse only
requires a pairing of degrees. It does not construct filtered pivots. -/
theorem failsPairingCutoff_eq_false_iff (b : Braid) (knot : IsKnot b) (survivor : Int) :
    failsPairingCutoff (homologyDegrees b) survivor = false ↔
      ∃ pairs : List QuantumPair,
        (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees) := by
  refine ⟨fun passes => ?_, fun ⟨pairs,shape⟩ => failsPairingCutoff_eq_false shape⟩
  let basis := homologyDegrees b
  have present : (0,survivor) ∈ basis := survivor_mem_of_failsPairingCutoff_eq_false passes
  let remaining := basis.erase (0,survivor)
  have remove : basis.Perm ((0,survivor) :: remaining) := List.perm_cons_erase present
  have removedPrefix (i : Int) : homologicalPrefix basis i =
      signedDegree i (0,survivor) + homologicalPrefix remaining i := prefix_perm remove i
  have removedRank (i q : Int) : upperQuantumRank basis i q =
      upperDegree i q (0,survivor) + upperQuantumRank remaining i q := upper_perm remove i q
  have bounds (i q : Int) : upperQuantumRank remaining i q ≤
      homologicalPrefix remaining (i-1) + upperQuantumRank remaining (i+1) (q+2) := by
    have accepts : violatesPairingCutoff basis survivor i q = false := by
      cases hit : violatesPairingCutoff basis survivor i q
      · rfl
      · have rejected := failsPairingCutoff_of_violation b knot survivor i q hit
        rw [rejected] at passes
        contradiction
    unfold violatesPairingCutoff at accepts
    simp only [decide_eq_false_iff_not, removedPrefix, removedRank] at accepts
    omega
  obtain ⟨pairs, shape⟩ := (exists_pairing_iff_cutoff remaining).mpr bounds
  exact ⟨pairs,remove.trans (shape.cons (0,survivor))⟩

private def degreeZeroQuanta (basis : List (Int × Int)) : List Int :=
  ((basis.filter fun g => g.1 == 0).map Prod.snd).eraseDups

private theorem mem_degreeZeroQuanta_iff {basis : List (Int × Int)} {survivor : Int} :
    survivor ∈ degreeZeroQuanta basis ↔ (0,survivor) ∈ basis := by
  simp only [degreeZeroQuanta, List.mem_eraseDups, List.mem_map, List.mem_filter, beq_iff_eq]
  refine ⟨fun ⟨g,⟨present,h⟩,q⟩ => ?_, fun present => ⟨(0,survivor),⟨present,rfl⟩,rfl⟩⟩
  rwa [← h, ← q]

/-- Enumerate the surviving quantum degrees that pass the ordinary
homology pairing test. -/
def possibleSurvivingDegrees (basis : List (Int × Int)) : List Int :=
  (degreeZeroQuanta basis).filter fun survivor => !failsPairingCutoff basis survivor

theorem mem_possibleSurvivingDegrees_iff {basis : List (Int × Int)} {survivor : Int} :
    survivor ∈ possibleSurvivingDegrees basis ↔ failsPairingCutoff basis survivor = false := by
  simp only [possibleSurvivingDegrees, List.mem_filter, Bool.not_eq_true', mem_degreeZeroQuanta_iff]
  exact ⟨And.right, fun passes => ⟨survivor_mem_of_failsPairingCutoff_eq_false passes,passes⟩⟩

/-- On a knot the enumerated quantum degrees are exactly the feasible
survivors of abstract pairings of its ordinary degrees. -/
theorem mem_possibleSurvivingDegrees_iff_pairing (b : Braid) (knot : IsKnot b)
    (survivor : Int) : survivor ∈ possibleSurvivingDegrees (homologyDegrees b) ↔
      ∃ pairs : List QuantumPair,
        (homologyDegrees b).Perm ((0,survivor) :: pairs.flatMap QuantumPair.degrees) :=
  mem_possibleSurvivingDegrees_iff.trans (failsPairingCutoff_eq_false_iff b knot survivor)

/-- The actual canonical filtration level is among the feasible
surviving quantum degrees. -/
theorem exists_canonicalLevel_mem_possibleSurvivingDegrees (b : Braid) (knot : IsKnot b) :
    ∃ survivor ∈ possibleSurvivingDegrees (homologyDegrees b),
      ∀ q, canonicalClassAbove b q ↔ q ≤ survivor := by
  obtain ⟨survivor,pairs,shape,filtration⟩ := homology_degree_pairing b knot
  exact ⟨survivor, (mem_possibleSurvivingDegrees_iff_pairing b knot survivor).mpr ⟨pairs,shape⟩,
    filtration⟩

/-- When ordinary bidegrees leave a unique feasible survivor, they
determine the canonical filtration level exactly. -/
theorem canonicalClassAbove_of_possibleSurvivingDegrees_singleton (b : Braid)
    (knot : IsKnot b) {survivor : Int}
    (unique : possibleSurvivingDegrees (homologyDegrees b) = [survivor]) (q : Int) :
    canonicalClassAbove b q ↔ q ≤ survivor := by
  obtain ⟨actual,listed,filtration⟩ := exists_canonicalLevel_mem_possibleSurvivingDegrees b knot
  rw [unique] at listed
  rw [← List.mem_singleton.mp listed]
  exact filtration q

private def outgoingCutoffDeficit (basis : List (Int × Int)) (q : Int) : Int :=
  upperQuantumRank basis 0 q - (homologicalPrefix basis (-1) + upperQuantumRank basis 1 (q+2))

private def incomingCutoffSpare (basis : List (Int × Int)) (q : Int) : Int :=
  homologicalPrefix basis (-2) + upperQuantumRank basis 0 (q+2) - upperQuantumRank basis (-1) q

private theorem cutoff_at_zero {basis : List (Int × Int)} {s q : Int} :
    violatesPairingCutoff basis s 0 q = false ↔
      outgoingCutoffDeficit basis q ≤ if q ≤ s then 1 else 0 := by
  simp [violatesPairingCutoff, upperDegree, signedDegree, outgoingCutoffDeficit]
  omega

private theorem cutoff_at_neg_one {basis : List (Int × Int)} {s q : Int} :
    violatesPairingCutoff basis s (-1) q = false ↔
      (if q+2 ≤ s then 1 else 0) ≤ incomingCutoffSpare basis q := by
  simp [violatesPairingCutoff, upperDegree, signedDegree, incomingCutoffSpare]
  omega

private theorem cutoff_independent_of_survivor (basis : List (Int × Int)) (s actual i q : Int)
    (other : i ≠ 0) (earlier : i ≠ -1) :
    violatesPairingCutoff basis s i q = violatesPairingCutoff basis actual i q := by
  simp [violatesPairingCutoff, upperDegree, signedDegree, Ne.symm other,
    show 0 ≠ i+1 by omega]

private def survivorLowerBound (basis : List (Int × Int)) : Option Int :=
  ((cutoffQuanta basis).filter fun q => decide (0 < outgoingCutoffDeficit basis q)).max?

private def survivorUpperCutoff (basis : List (Int × Int)) : Option Int :=
  (((cutoffQuanta basis).filter fun q => decide (incomingCutoffSpare basis q ≤ 0)).min?).map (·+2)

/-- Apply the bounds from the two homological degrees whose cutoff
inequalities depend on the survivor. For knot homology these bounds
filter out exactly the infeasible surviving degrees. -/
def survivingDegreesInCutoffInterval (basis : List (Int × Int)) : List Int :=
  let lower := survivorLowerBound basis
  let upper := survivorUpperCutoff basis
  (degreeZeroQuanta basis).filter fun s =>
    (lower.all fun q => decide (q ≤ s)) && (upper.all fun q => decide (s < q))

private theorem lower_bound_iff (basis : List (Int × Int)) (s : Int) :
    ((survivorLowerBound basis).all fun q => decide (q ≤ s)) = true ↔
      ∀ q ∈ cutoffQuanta basis, 0 < outgoingCutoffDeficit basis q → q ≤ s := by
  let qlist := (cutoffQuanta basis).filter fun q => decide (0 < outgoingCutoffDeficit basis q)
  change (qlist.max?.all fun q => decide (q ≤ s)) = true ↔ _
  have member (q : Int) : q ∈ qlist ↔
      q ∈ cutoffQuanta basis ∧ 0 < outgoingCutoffDeficit basis q := by simp [qlist]
  cases found : qlist.max? with
  | none =>
    have empty := List.max?_eq_none_iff.mp found
    refine ⟨fun _ q hasCut deficient => ?_, fun _ => rfl⟩
    have impossible := (member q).mpr ⟨hasCut,deficient⟩
    simp [empty] at impossible
  | some max =>
    obtain ⟨maxIn,upper⟩ := List.max?_eq_some_iff.mp found
    have strip := (member max).mp maxIn
    simp only [Option.all_some, decide_eq_true_eq]
    exact ⟨fun h q hq deficient => Int.le_trans (upper q ((member q).mpr ⟨hq,deficient⟩)) h,
      fun all => all max strip.1 strip.2⟩

private theorem upper_bound_iff (basis : List (Int × Int)) (s : Int) :
    ((survivorUpperCutoff basis).all fun q => decide (s < q)) = true ↔
      ∀ q ∈ cutoffQuanta basis, incomingCutoffSpare basis q ≤ 0 → s < q+2 := by
  let qlist := (cutoffQuanta basis).filter fun q => decide (incomingCutoffSpare basis q ≤ 0)
  change ((qlist.min?.map (·+2)).all fun q => decide (s < q)) = true ↔ _
  have member (q : Int) : q ∈ qlist ↔
      q ∈ cutoffQuanta basis ∧ incomingCutoffSpare basis q ≤ 0 := by simp [qlist]
  cases found : qlist.min? with
  | none =>
    have empty := List.min?_eq_none_iff.mp found
    refine ⟨fun _ q hasCut tight => ?_, fun _ => rfl⟩
    have impossible := (member q).mpr ⟨hasCut,tight⟩
    simp [empty] at impossible
  | some min =>
    obtain ⟨minIn,lower⟩ := List.min?_eq_some_iff.mp found
    have strip := (member min).mp minIn
    simp only [Option.map_some, Option.all_some, decide_eq_true_eq]
    refine ⟨fun h q hq tight => ?_, fun all => all min strip.1 strip.2⟩
    have le := lower q ((member q).mpr ⟨hq,tight⟩)
    omega

private theorem failsPairingCutoff_eq_false_of_no_hits {basis : List (Int × Int)}
    {s : Int} (present : (0,s) ∈ basis)
    (bound : ∀ i q, q ∈ cutoffQuanta basis → violatesPairingCutoff basis s i q = false) :
    failsPairingCutoff basis s = false := by
  unfold failsPairingCutoff
  simp [present, List.any_eq_false]
  exact fun i _ _ q hq => bound i q hq

/-- For a knot, the two cutoff bounds give exactly the same surviving
degrees as checking every proposed survivor against every cutoff. -/
theorem survivingDegreesInCutoffInterval_eq (b : Braid) (knot : IsKnot b) :
    survivingDegreesInCutoffInterval (homologyDegrees b) =
      possibleSurvivingDegrees (homologyDegrees b) := by
  let basis := homologyDegrees b
  obtain ⟨actual,pairs,shape,_⟩ := homology_degree_pairing b knot
  have actualBounds (i q : Int) : violatesPairingCutoff basis actual i q = false :=
    violatesPairingCutoff_eq_false shape i q
  change survivingDegreesInCutoffInterval basis = possibleSurvivingDegrees basis
  unfold survivingDegreesInCutoffInterval possibleSurvivingDegrees
  apply List.filter_congr
  intro s inColumn
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', lower_bound_iff, upper_bound_iff]
  refine ⟨fun ⟨lower,upper⟩ => ?_, fun passes => ?_⟩
  · apply failsPairingCutoff_eq_false_of_no_hits (mem_degreeZeroQuanta_iff.mp inColumn)
    intro i q hq
    by_cases zero : i = 0
    · subst i
      apply cutoff_at_zero.mpr
      have admitted := cutoff_at_zero.mp (actualBounds 0 q)
      by_cases positive : 0 < outgoingCutoffDeficit basis q
      · simp [lower q hq positive]
        split at admitted <;> omega
      · split <;> omega
    · by_cases negative : i = -1
      · subst i
        apply cutoff_at_neg_one.mpr
        have admitted := cutoff_at_neg_one.mp (actualBounds (-1) q)
        by_cases tight : incomingCutoffSpare basis q ≤ 0
        · have strict := upper q hq tight
          simp [show ¬ q+2 ≤ s by omega]
          split at admitted <;> omega
        · split <;> omega
      · rw [cutoff_independent_of_survivor basis s actual i q zero negative]
        exact actualBounds i q
  · obtain ⟨candidatePairs,candidateShape⟩ := (failsPairingCutoff_eq_false_iff b knot s).mp passes
    change basis.Perm ((0,s) :: candidatePairs.flatMap QuantumPair.degrees) at candidateShape
    constructor
    · intro q _ positive
      have admits := cutoff_at_zero.mp (violatesPairingCutoff_eq_false candidateShape 0 q)
      split at admits <;> omega
    · intro q _ tight
      have admits := cutoff_at_neg_one.mp (violatesPairingCutoff_eq_false candidateShape (-1) q)
      split at admits <;> omega

/-- Every occupied degree-zero bidegree between two feasible survivors
is itself a feasible survivor. -/
theorem mem_possibleSurvivingDegrees_of_between (b : Braid) (knot : IsKnot b)
    {low s high : Int} (below : low ≤ s) (above : s ≤ high)
    (lowIn : low ∈ possibleSurvivingDegrees (homologyDegrees b))
    (highIn : high ∈ possibleSurvivingDegrees (homologyDegrees b))
    (present : (0,s) ∈ homologyDegrees b) : s ∈ possibleSurvivingDegrees (homologyDegrees b) := by
  rw [← survivingDegreesInCutoffInterval_eq b knot] at lowIn highIn ⊢
  simp only [survivingDegreesInCutoffInterval, List.mem_filter, Bool.and_eq_true,
    lower_bound_iff, upper_bound_iff, mem_degreeZeroQuanta_iff] at lowIn highIn ⊢
  exact ⟨present, fun q hq deficit => Int.le_trans (lowIn.2.1 q hq deficit) below,
    fun q hq tight => Int.lt_of_le_of_lt above (highIn.2.2 q hq tight)⟩

/-- Search for a unit-Jones knot whose ordinary bidegrees rule out the
degree pairing with survivor zero required of the unknot. -/
def checkJonesCounterexampleByCutoff (b : Braid) : Bool :=
  (ClosurePermutation.cycleCount (b.word.map Crossing.index) == 1) &&
    CoefficientSupport.checkUnitJones b && failsPairingCutoff (homologyDegrees b) 0

theorem checkJonesCounterexampleByCutoff_eq_true_iff (b : Braid) :
    checkJonesCounterexampleByCutoff b = true ↔ IsKnot b ∧
      jonesCoefficient b = oneCoefficient ∧ failsPairingCutoff (homologyDegrees b) 0 = true := by
  simp only [checkJonesCounterexampleByCutoff, Bool.and_eq_true, beq_iff_eq,
    CoefficientSupport.checkUnitJones_eq_true_iff, and_assoc]
  rw [IsKnot, ClosurePermutation.componentCount_eq_cycleCount b.word]

/-- The accepted braid witnesses the existential counterexample statement. -/
theorem exists_counterexample_of_checkJonesCounterexampleByCutoff {b : Braid}
    (accepted : checkJonesCounterexampleByCutoff b = true) :
    ∃ c : Braid, IsKnot c ∧ jonesCoefficient c = oneCoefficient ∧ ¬ IsUnknot c := by
  obtain ⟨knot,unit,cutoff⟩ := (checkJonesCounterexampleByCutoff_eq_true_iff b).mp accepted
  exact ⟨b,knot,unit,not_isUnknot_of_failsPairingCutoff b cutoff⟩

end Jones.Khovanov.Reduction
