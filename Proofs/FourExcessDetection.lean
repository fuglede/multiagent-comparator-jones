import Proofs.FiveStrandAdequacy
import Proofs.FourStrandSevenCrossings

/-!
# Jones detection with at most four excess crossings

The width and adequacy reductions leave only a family on four strands.
The seven-crossing theorem certifies detection for that entire family.
Knot parity also allows the bound to be stated as five excess crossings.
-/

namespace Jones

/-- Every knot word with crossing excess at most four satisfies Jones
unknot detection. -/
theorem detectsUnknot_of_excess_le_four (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 4) : IsUnknot b := by
  refine BoundaryDouble.detects_four_excess_iff_four_strands.mpr ?_ b knot unit length
  intro small smallKnot smallUnit gaps core
  obtain ⟨n,w⟩ := small
  change n = 3 at gaps
  subst n
  rcases core with ⟨_,seven,_⟩ | ⟨impossible,_,_⟩
  · exact FourStrandSevenCrossings.detects_for_four_strands_length_le_seven w
      (Nat.le_of_eq seven) smallKnot smallUnit
  · nomatch impossible

/-- Knot parity excludes excess five, so the four-excess theorem also
applies at a bound of five. -/
theorem detectsUnknot_of_excess_le_five (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ b.gaps + 5) : IsUnknot b := by
  have parity := ClosurePermutation.word_length_parity_of_isKnot b knot
  exact detectsUnknot_of_excess_le_four b knot unit (by omega)

/-- Jones detects the unknot for closures of braid words with at most
eight crossings, without a bound on the number of strands. -/
theorem detectsUnknot_of_word_length_le_eight (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient)
    (length : b.word.length ≤ 8) : IsUnknot b := by
  by_cases width : b.gaps ≤ 2
  · exact TL₃.detectsUnknot_of_gaps_le_two b width unit
  · exact detectsUnknot_of_excess_le_five b knot unit (by omega)

/-- Any knot counterexample needs at least six excess crossings and at
least nine crossings in every representative braid word. -/
theorem counterexample_word_bounds (b : Braid) (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (nontrivial : ¬ IsUnknot b) :
    b.gaps + 6 ≤ b.word.length ∧ 9 ≤ b.word.length := by
  have excess : ¬ b.word.length ≤ b.gaps + 5 :=
    fun h => nontrivial (detectsUnknot_of_excess_le_five b knot unit h)
  have short : ¬ b.word.length ≤ 8 :=
    fun h => nontrivial (detectsUnknot_of_word_length_le_eight b knot unit h)
  omega

/-- The multiplicities and widths still needed for detection at excess six.
The residual list records all occurrences above the first two per gap. -/
def sixExcessCore (b : Braid) : Prop :=
  3 ≤ b.gaps ∧ b.gaps ≤ 6 ∧ b.word.length = b.gaps + 6 ∧
    ∃ residual : List (Fin b.gaps), b.gaps + residual.length = 6 ∧
      ∀ i : Fin b.gaps, (b.word.map Crossing.index).count i = 2 + residual.count i

/-- Detection at crossing excess at most six is equivalent to detection
in the four residual widths, with the indicated multiplicities. -/
theorem detects_excess_six_iff :
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      b.word.length ≤ b.gaps + 6 → IsUnknot b) ↔
    (∀ b : Braid, IsKnot b → jonesCoefficient b = oneCoefficient →
      sixExcessCore b → IsUnknot b) := by
  constructor
  · intro detect b knot unit core
    exact detect b knot unit (Nat.le_of_eq core.2.2.1)
  · intro detect b knot unit length
    obtain ⟨small,move,smallKnot,_,bound,slack,repeated⟩ :=
      SingletonCut.reduce_width_by_excess b knot
    have smallUnit := (jonesCoefficient_markov move).symm.trans unit
    apply move.trans
    by_cases smallWidth : small.gaps ≤ 2
    · exact TL₃.detectsUnknot_of_gaps_le_two small smallWidth smallUnit
    by_cases smallExcess : small.word.length ≤ small.gaps + 5
    · exact detectsUnknot_of_excess_le_five small smallKnot smallUnit smallExcess
    obtain ⟨residual,letters,counts⟩ :=
      GeneratorRepetition.extra_indices_after_two small smallKnot (fun i once => by
        have double := repeated i
        omega)
    exact detect small smallKnot smallUnit ⟨by omega,by omega,by omega,residual,by omega,counts⟩

end Jones
