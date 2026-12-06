import Proofs.EKTClaspTwistTransfer

/-!
# Integer transfer for positive EKT clasp words at parameter two

The two tangle boxes stay fixed. Their terminal weights have a common
denominator of `2^36`, and scaling each positive crossing by eight
gives integer weights for the two local smoothings.
-/

namespace Jones.EKT

open BoundaryMatchingTransfer Lean.Grind

private def terminal : Array Int := #[
  -1045512184886499658628, 1084556276805067249, 246002867032117566736,
  4462013951559366283264, -255189712189427588, -4628645469952934912,
  -255189712189427588, -1049885635661027360768, -1049885635661027360768,
  1089093051753631744, 1089093051753631744, 1089093051753631744,
  1089093051753631744, -292057776128]

private theorem terminal_cast (m : Fin 14) :
    (terminal[m.val]! : Rat) = (2 : Rat)^36 *
      claspState 2 [] tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) m := by
  revert m
  decide +kernel

private def scaledCap (loops : Nat) : Int := if loops = 0 then 4 else -17

private theorem scaledCap_cast (m : Fin 14) (i : Fin 3) :
    (scaledCap (Strands4.model.appendSmoothing m (i,true)).1 : Rat) =
      (8 : Rat)*(1/2 : Rat)*TwoPassTrace.loopValue 2 ^ (Strands4.model.appendSmoothing m (i,true)).1 := by
  have small : ∀ (m : Fin 14) (i : Fin 3), (Strands4.model.appendSmoothing m (i,true)).1 ≤ 1 := by
    decide +kernel
  let k := (Strands4.model.appendSmoothing m (i,true)).1
  have bound : k ≤ 1 := small m i
  have cases : k = 0 ∨ k = 1 := by omega
  change (scaledCap k : Rat) = (8 : Rat)*(1/2 : Rat)*TwoPassTrace.loopValue 2 ^ k
  rcases cases with h | h <;> rw [h] <;> decide +kernel

private def scaledVector (word : List (Fin 3)) : Array Int :=
  word.foldr (fun i tail => Array.ofFn fun m =>
    let (loops,target) := Strands4.model.appendSmoothing m (i,true)
    16*tail[m.val]! + scaledCap loops*tail[target.val]!) terminal

private theorem lookup (f : Fin 14 → Int) (m : Fin 14) : (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

private theorem scaledVector_cast (word : List (Fin 3)) (m : Fin 14) :
    ((scaledVector word)[m.val]! : Rat) = (2 : Rat)^36 * (8 : Rat)^word.length *
      claspState 2 (word.map fun i => ⟨i,.positive⟩) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) m := by
  induction word generalizing m with
  | nil => simpa only [scaledVector, List.foldr_nil, List.length_nil, Rat.pow_zero, Rat.mul_one, List.map_nil]
      using terminal_cast m
  | cons i word ih =>
    let step := Strands4.model.appendSmoothing m (i,true)
    simp only [scaledVector, List.foldr_cons, lookup, List.map_cons, claspState_cons]
    rw [show (2 : Rat)^Sign.positive.exponent = 2 by decide +kernel,
      show (2 : Rat)^(-Sign.positive.exponent) = (1/2 : Rat) by decide +kernel]
    change ((16 * (scaledVector word)[m.val]! + scaledCap step.1 * (scaledVector word)[step.2.val]! : Int) : Rat) =
      (2 : Rat)^36 * (8 : Rat)^(word.length+1) *
        ((2 : Rat)*claspState 2 (word.map fun j => ⟨j,.positive⟩) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) m +
          (1/2 : Rat)*TwoPassTrace.loopValue 2^step.1*
            claspState 2 (word.map fun j => ⟨j,.positive⟩) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) step.2)
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, ih m, ih step.2, Rat.pow_succ]
    have cap : (scaledCap step.1 : Rat) = (8 : Rat)*(1/2 : Rat)*TwoPassTrace.loopValue 2 ^ step.1 :=
      scaledCap_cast m i
    rw [cap]
    grind

/-- Positive clasp evaluation at parameter two, scaled by `2^36 * 8^length`. -/
def scaledClaspAtTwo (word : List (Fin 3)) : Int := (scaledVector word)[Strands4.model.identity.val]!

theorem scaledClaspAtTwo_correct (word : List (Fin 3)) :
    (scaledClaspAtTwo word : Rat) = (2 : Rat)^36 * (8 : Rat)^word.length *
      claspEvaluation 2 (word.map fun i => ⟨i,.positive⟩) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) :=
  scaledVector_cast word Strands4.model.identity

end Jones.EKT
