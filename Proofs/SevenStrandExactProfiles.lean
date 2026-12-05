import Proofs.SevenStrandTwoPass
import Proofs.DoubledPassEvaluation
import Proofs.JonesHorizontalReflection
import Proofs.JonesExactRadix

/-! Exact Jones classification of the 64 ascending profiles. -/

namespace Jones.DoubledTwoPass

open DoubledPassEvaluation HorizontalReflection

/-- Pair the signs from the two ascending passes at each gap. Reading
these pairs as descending passes reflects the braid in its columns. -/
def profilePairs (l r a b c d : Sign) : List (Sign × Sign) :=
  (List.finRange 6).map fun i => (sevenStrandProfile l r a b i,sevenStrandProfile l r c d i)

/-- The remaining profiles have equal outer signs and one of the four
middle signs opposite to that common sign. -/
def survivesExactValue (l r a b c d : Sign) : Prop :=
  l = r ∧ ([a,b,c,d].filter fun s => s != l).length = 1

private theorem exact_tests : ∀ l r a b c d : Sign,
    scaledValue 2 (profilePairs l r a b c d) = loop 2 ↔ survivesExactValue l r a b c d := by
  intro l r a b c d
  cases l <;> cases r <;> cases a <;> cases b <;> cases c <;> cases d <;>
    unfold survivesExactValue <;> decide +kernel

/-- Every ascending profile with unit Jones polynomial is among the
eight profiles surviving evaluation at the bracket parameter two. -/
theorem exact_value_profile_of_unit (l r a b c d : Sign)
    (unit : jonesCoefficient ⟨6,signedPass (List.finRange 6) (sevenStrandProfile l r a b) ++
      signedPass (List.finRange 6) (sevenStrandProfile l r c d)⟩ = oneCoefficient) :
    survivesExactValue l r a b c d := by
  let w := signedPass (List.finRange 6) (sevenStrandProfile l r a b) ++
    signedPass (List.finRange 6) (sevenStrandProfile l r c d)
  have reflected := (jonesCoefficient_reflect w).trans unit
  have evaluation := scaledValue_of_unit 2 (by decide) (profilePairs l r a b c d)
  have value : scaledValue 2 (profilePairs l r a b c d) = loop 2 := evaluation reflected
  exact (exact_tests ..).mp value

private def exactRadix : Int := 4294967296

private theorem exact_large_tests : ∀ l r a b c d : Sign,
    survivesExactValue l r a b c d →
      scaledValue (exactRadix : Rat) (profilePairs l r a b c d) = loop (exactRadix : Rat) := by
  intro l r a b c d
  cases l <;> cases r <;> cases a <;> cases b <;> cases c <;> cases d <;>
    unfold survivesExactValue <;> decide +kernel

/-- The eight survivors have exactly unit Jones coefficients. The
integer bracket parameter is larger than every coefficient magnitude
of the difference from one, so evaluation determines that difference. -/
theorem unit_of_exact_value_profile (l r a b c d : Sign) (profile : survivesExactValue l r a b c d) :
    jonesCoefficient ⟨6,signedPass (List.finRange 6) (sevenStrandProfile l r a b) ++
      signedPass (List.finRange 6) (sevenStrandProfile l r c d)⟩ = oneCoefficient := by
  let w := signedPass (List.finRange 6) (sevenStrandProfile l r a b) ++
    signedPass (List.finRange 6) (sevenStrandProfile l r c d)
  have evaluation := evaluate_of_scaledValue (exactRadix : Rat) (by decide +kernel) (by decide +kernel)
    (profilePairs l r a b c d) (exact_large_tests l r a b c d profile)
  have large : 2^((⟨6,w.map reflectCrossing⟩ : Braid).gaps + 2*(⟨6,w.map reflectCrossing⟩ : Braid).word.length)+1
      < exactRadix.natAbs := by
    change 2^30+1 < exactRadix.natAbs
    decide
  exact (jonesCoefficient_reflect w).symm.trans
    (jones_unit_of_large_evaluation ⟨6,w.map reflectCrossing⟩ exactRadix large evaluation)

/-- The signed ascending profiles have unit Jones polynomial exactly
in the eight specified cases. -/
theorem exact_ascending_unit_iff (l r a b c d : Sign) :
    jonesCoefficient ⟨6,signedPass (List.finRange 6) (sevenStrandProfile l r a b) ++
      signedPass (List.finRange 6) (sevenStrandProfile l r c d)⟩ = oneCoefficient ↔
    survivesExactValue l r a b c d :=
  ⟨exact_value_profile_of_unit l r a b c d,unit_of_exact_value_profile l r a b c d⟩

end Jones.DoubledTwoPass
