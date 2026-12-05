import Proofs.ExactJonesEvaluator
import Proofs.ClosurePermutation
import Proofs.ThreeStrandDetection

/-!
# A bounded exact search of four-strand braids

The search uses the verified sparse reference evaluator. Pruning keeps one
representative of each mirror pair and tests knothood before Jones evaluation.
-/

namespace Jones.FourBraidSearch

open ExactEvaluator SparseLaurent

abbrev Word := BraidWord 3

def closedBraid (word : Word) : Braid := ⟨3, word⟩

private def alphabet : List (Crossing 3) :=
  (List.finRange 3).flatMap fun i => [⟨i, .positive⟩, ⟨i, .negative⟩]

private theorem mem_alphabet (c : Crossing 3) : c ∈ alphabet := by
  obtain ⟨i, s⟩ := c
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_finRange i, ?_⟩
  cases s <;> simp

private def wordsOfLength : Nat → List Word
  | 0 => [[]]
  | len + 1 => alphabet.flatMap fun c => (wordsOfLength len).map (c :: ·)

private theorem mem_wordsOfLength (word : Word) (len : Nat) :
    word ∈ wordsOfLength len ↔ word.length = len := by
  induction len generalizing word with
  | zero => simp [wordsOfLength]
  | succ len ih =>
    cases word with
    | nil => simp [wordsOfLength, List.mem_flatMap]
    | cons c tail =>
      constructor
      · intro h
        obtain ⟨a, _, hm⟩ := List.mem_flatMap.mp h
        obtain ⟨ys, hy, eq⟩ := List.mem_map.mp hm
        have hlength := (ih ys).mp hy
        rw [← eq, List.length_cons, hlength]
      · intro h
        exact List.mem_flatMap.mpr ⟨c, mem_alphabet c, List.mem_map.mpr
          ⟨tail, (ih tail).mpr (Nat.succ.inj h), rfl⟩⟩

/-- All signed words of length at most the supplied bound. -/
def wordsThrough (bound : Nat) : List Word :=
  (List.range (bound + 1)).flatMap wordsOfLength

theorem mem_wordsThrough (word : Word) (bound : Nat) :
    word ∈ wordsThrough bound ↔ word.length ≤ bound := by
  simp only [wordsThrough, List.mem_flatMap, List.mem_range, mem_wordsOfLength]
  constructor
  · rintro ⟨_, h, rfl⟩
    omega
  · intro h
    exact ⟨word.length, by omega, rfl⟩

/-- The Boolean knot test is the checked single-cycle criterion. -/
def isKnotClosure (word : Word) : Bool :=
  ClosurePermutation.cycleCount (word.map Crossing.index) == 1

theorem isKnotClosure_iff (word : Word) : isKnotClosure word = true ↔ IsKnot (closedBraid word) := by
  simp only [isKnotClosure, beq_iff_eq, closedBraid, IsKnot,
    ClosurePermutation.componentCount_eq_cycleCount]

private theorem coefficient_eq_zero_of_not_mem (p : Polynomial) (e : Int)
    (h : e ∉ p.map Prod.fst) : coefficient p e = 0 := by
  induction p with
  | nil => rfl
  | cons term tail ih =>
    obtain ⟨d, a⟩ := term
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [coefficient, List.map_cons, List.sum_cons, h.1, ↓reduceIte]
    change 0 + coefficient tail e = 0
    simp [ih h.2]

/-- Test the coefficient of zero and every exponent present in the list.
The theorem does not require the sparse list to be in canonical order. -/
def polynomialIsOne (p : Polynomial) : Bool :=
  (0 :: p.map Prod.fst).all fun e => coefficient p e == oneCoefficient e

theorem polynomialIsOne_iff (p : Polynomial) :
    polynomialIsOne p = true ↔ coefficient p = oneCoefficient := by
  simp only [polynomialIsOne, List.all_eq_true, beq_iff_eq]
  constructor
  · intro test
    funext e
    by_cases h : e ∈ 0 :: p.map Prod.fst
    · exact test _ h
    · simp only [List.mem_cons, not_or] at h
      rw [coefficient_eq_zero_of_not_mem p e h.2]
      simp [oneCoefficient, h.1]
  · intro h e _
    exact congrFun h e

def hasUnitJones (word : Word) : Bool := polynomialIsOne (referencePolynomial (closedBraid word))

theorem hasUnitJones_iff (word : Word) :
    hasUnitJones word = true ↔ jonesCoefficient (closedBraid word) = oneCoefficient := by
  rw [hasUnitJones, polynomialIsOne_iff]
  rw [show coefficient (referencePolynomial (closedBraid word)) =
    jonesCoefficient (closedBraid word) from funext (referencePolynomial_correct _)]

def mirror (word : Word) : Word :=
  word.map fun c => ⟨c.index, c.sign.flip⟩

theorem mirror_mirror (word : Word) : mirror (mirror word) = word := by
  induction word with
  | nil => rfl
  | cons c tail ih =>
    change ⟨c.index, c.sign.flip.flip⟩ :: mirror (mirror tail) = c :: tail
    rw [ih]
    cases c with
    | mk i s => cases s <;> rfl

theorem mirror_length (word : Word) : (mirror word).length = word.length :=
  List.length_map _

theorem mirror_knot (word : Word) : isKnotClosure (mirror word) = isKnotClosure word := by
  simp [isKnotClosure, mirror, List.map_map, Function.comp_def]

theorem mirror_unit (word : Word) :
    hasUnitJones (mirror word) = true ↔ hasUnitJones word = true := by
  rw [hasUnitJones_iff, hasUnitJones_iff]
  have atMirror (w : Word) (e : Int) :
      jonesCoefficient (closedBraid (mirror w)) e = jonesCoefficient (closedBraid w) (-e) :=
    ThreeStrand.jonesCoefficient_mirror w e
  have preserve (w : Word) (h : jonesCoefficient (closedBraid w) = oneCoefficient) :
      jonesCoefficient (closedBraid (mirror w)) = oneCoefficient := by
    funext e
    rw [atMirror, h]
    simp [oneCoefficient]
  exact ⟨fun h => mirror_mirror word ▸ preserve (mirror word) h, preserve word⟩

private def canonical : Word → Bool
  | [] => true
  | c :: _ => c.sign == .positive

private theorem canonical_or_mirror (word : Word) :
    canonical word = true ∨ canonical (mirror word) = true := by
  cases word with
  | nil => exact .inl rfl
  | cons c tail =>
    cases c with
    | mk i s => cases s <;> simp [canonical, mirror, Sign.flip]

/-- Evaluate Jones before knothood in the comparison run. -/
def unpruned (bound : Nat) : List Word :=
  (wordsThrough bound).filter fun w => hasUnitJones w && isKnotClosure w

/-- Test knothood, then evaluate the exact reference only on the chosen
mirror representative. Each retained word contributes itself and its mirror
to the candidate list. -/
def pruned (bound : Nat) : List Word :=
  ((wordsThrough bound).filter fun w => isKnotClosure w && canonical w && hasUnitJones w).flatMap
    fun w => [w, mirror w]

theorem mem_unpruned (word : Word) (bound : Nat) :
    word ∈ unpruned bound ↔ word.length ≤ bound ∧
      jonesCoefficient (closedBraid word) = oneCoefficient ∧ IsKnot (closedBraid word) := by
  simp only [unpruned, List.mem_filter, Bool.and_eq_true, mem_wordsThrough,
    hasUnitJones_iff, isKnotClosure_iff]

/-- Both runs are complete for the same length-bounded family. -/
theorem mem_pruned_iff (word : Word) (bound : Nat) :
    word ∈ pruned bound ↔ word ∈ unpruned bound := by
  simp only [pruned, unpruned, List.mem_flatMap, List.mem_filter, Bool.and_eq_true,
    mem_wordsThrough, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨w, ⟨hlen, ⟨hknot, _⟩, hunit⟩, hword⟩
    rcases hword with h | h
    · subst word
      exact ⟨hlen, hunit, hknot⟩
    · subst word
      refine ⟨?_, (mirror_unit w).mpr hunit, ?_⟩
      · rwa [mirror_length]
      · rwa [mirror_knot]
  · rintro ⟨hlen, hunit, hknot⟩
    rcases canonical_or_mirror word with hcan | hcan
    · exact ⟨word, ⟨hlen, ⟨hknot, hcan⟩, hunit⟩, .inl rfl⟩
    · refine ⟨mirror word, ⟨?_, ⟨?_, hcan⟩, (mirror_unit word).mpr hunit⟩, .inr ?_⟩
      · rwa [mirror_length]
      · rwa [mirror_knot]
      · exact (mirror_mirror word).symm

end Jones.FourBraidSearch
