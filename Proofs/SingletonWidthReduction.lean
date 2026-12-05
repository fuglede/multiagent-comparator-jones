import Proofs.GeneratorRepetition
import Proofs.SingletonCutMarkov
import Proofs.SingletonCutProduct
import Proofs.JonesMarkovInvariance
import Proofs.JonesValueAtOne

/-!
# Width reduction at every singleton generator

The overlapping product at a singleton cut uses one fewer gap and
one fewer crossing. Iterating this transformation preserves the word
length above the gap count and removes every singleton generator.
-/

namespace Jones.SingletonCut

open ExactEvaluator SparseLaurent ResolutionThreeRoutings

/-- Collapse a singleton generator at a specified position. Both the
gap count and word length drop by one. -/
theorem collapse_singleton (front back : BraidWord n) (c : Crossing n)
    (unique : ∀ d ∈ back ++ front, d.index.val ≠ c.index.val) :
    ∃ small : Braid, small.gaps+1 = n ∧ small.word.length+1 = (front ++ c :: back).length ∧
      MarkovEquivalent ⟨n,front ++ c :: back⟩ small := by
  obtain ⟨⟨cut, bound⟩,s⟩ := c
  dsimp only at unique
  generalize size : n-(cut+1) = width
  have dim : n = cut+width+1 := by omega
  subst n
  obtain ⟨low,high,hl,hh⟩ := unshift_intervals (left := cut) (right := width) (back ++ front)
  have grouped := GeneratorCut.group_singleton front back (⟨seam cut width,s⟩ : Crossing (cut+width+1)) unique
  dsimp only [seam] at grouped
  rw [← hl, ← hh] at grouped
  have lengths := GeneratorCut.length_partition cut (back ++ front) unique
  rw [← hl, ← hh] at lengths
  simp only [List.length_map, List.length_append] at lengths
  refine ⟨overlap low high,rfl,?_,grouped.1.trans (word_markov_overlap s low high)⟩
  simp only [overlap, List.length_append, List.length_map, List.length_cons]
  omega

/-- A generator of multiplicity one can always be eliminated by Markov
moves, reducing both the word length and the braid width by one. -/
theorem collapse_singleton_at (b : Braid) (i : Fin b.gaps)
    (once : (b.word.map Crossing.index).count i = 1) :
    ∃ small : Braid, small.gaps+1 = b.gaps ∧ small.word.length+1 = b.word.length ∧
      MarkovEquivalent b small := by
  obtain ⟨n,w⟩ := b
  obtain ⟨front,c,back,rfl,_,unique⟩ := GeneratorCut.split_of_count_one w i once
  exact collapse_singleton front back c unique

/-- Repeated singleton collapse preserves the word length above the
gap count and produces a representative without singleton generators. -/
theorem representative_without_singletons (b : Braid) :
    ∃ small : Braid, MarkovEquivalent b small ∧ small.gaps ≤ b.gaps ∧
      small.word.length + b.gaps = b.word.length + small.gaps ∧
      ∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≠ 1 := by
  classical
  by_cases hasSingleton : ∃ i : Fin b.gaps, (b.word.map Crossing.index).count i = 1
  · obtain ⟨i, once⟩ := hasSingleton
    obtain ⟨next, gaps, letters, move⟩ := collapse_singleton_at b i once
    have less : next.gaps < b.gaps := by omega
    obtain ⟨small, later, lower, extra, none⟩ := representative_without_singletons next
    exact ⟨small,move.trans later,by omega,by omega,none⟩
  · exact ⟨b,.refl _,Nat.le_refl _,rfl,fun i h => hasSingleton ⟨i,h⟩⟩
termination_by b.gaps

/-- Knot closure is preserved by Markov equivalence. -/
theorem isKnot_of_markov {a b : Braid} (move : MarkovEquivalent a b) (knot : IsKnot a) : IsKnot b := by
  have same := jonesCoefficient_markov move
  have coefficients : coefficient (referencePolynomial a) = coefficient (referencePolynomial b) := by
    funext e
    simp only [referencePolynomial_correct,same]
  have values : valueAtOne (referencePolynomial a) = valueAtOne (referencePolynomial b) :=
    weightedSum_congr coefficients (fun _ => 1)
  rw [jones_value_at_one_of_knot a knot,jones_value_at_one] at values
  have nonzero := componentCount_positive (crossedRows b.word)
  have degree : (2 : Nat) ^ (componentCount (crossedRows b.word)-1) = 1 := by
    have abs := congrArg Int.natAbs values.symm
    simpa only [Int.natAbs_pow, show (-2 : Int).natAbs = 2 from rfl, show (1 : Int).natAbs = 1 from rfl,
      crossedRows] using abs
  have samePower : (2 : Nat) ^ (componentCount (crossedRows b.word)-1) = 2^0 := degree
  have exp := (Nat.pow_right_inj (a := 2) (by decide)).mp samePower
  show componentCount (crossedRows b.word) = 1
  omega

/-- For knot closures, the number of crossings above the gap count
bounds the number of gaps needed in a Markov-equivalent representative. -/
theorem reduce_width_by_excess (b : Braid) (knot : IsKnot b) :
    ∃ small : Braid, MarkovEquivalent b small ∧ IsKnot small ∧
      small.gaps ≤ b.gaps ∧ small.gaps + b.gaps ≤ b.word.length ∧
      small.word.length + b.gaps = b.word.length + small.gaps ∧
      ∀ i : Fin small.gaps, (small.word.map Crossing.index).count i ≥ 2 := by
  obtain ⟨small,move,lower,extra,none⟩ := representative_without_singletons b
  have smallKnot := isKnot_of_markov move knot
  obtain ⟨residual,length,counts⟩ := GeneratorRepetition.extra_indices_after_two small smallKnot none
  refine ⟨small,move,smallKnot,lower,by omega,extra,?_⟩
  intro i
  rw [counts]
  omega

/-- A representative of minimum braid width has no singleton generator. -/
theorem no_singletons_of_minimal_width (b : Braid)
    (minimal : ∀ a : Braid, MarkovEquivalent b a → b.gaps ≤ a.gaps)
    (i : Fin b.gaps) : (b.word.map Crossing.index).count i ≠ 1 := by
  intro once
  obtain ⟨small,gaps,_,move⟩ := collapse_singleton_at b i once
  have lower := minimal small move
  omega

/-- A knot word of minimum braid width has at least two crossings per gap. -/
theorem twice_in_minimal_width_knot (b : Braid) (knot : IsKnot b)
    (minimal : ∀ a : Braid, MarkovEquivalent b a → b.gaps ≤ a.gaps) :
    2*b.gaps ≤ b.word.length :=
  GeneratorRepetition.length_ge_twice_gaps_of_no_singletons b knot (no_singletons_of_minimal_width b minimal)

/-- Detection through a fixed width implies detection for knots whose
crossing excess is at most that width. -/
theorem detects_of_excess_le (k : Nat)
    (detects : ∀ a : Braid, a.gaps ≤ k → IsKnot a → jonesCoefficient a = oneCoefficient → IsUnknot a)
    (b : Braid) (knot : IsKnot b) (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + k) : IsUnknot b := by
  obtain ⟨small,move,smallKnot,_,bound,_,_⟩ := reduce_width_by_excess b knot
  have width : small.gaps ≤ k := by omega
  have smallUnit := (jonesCoefficient_markov move).symm.trans unit
  exact move.trans (detects small width smallKnot smallUnit)

end Jones.SingletonCut
