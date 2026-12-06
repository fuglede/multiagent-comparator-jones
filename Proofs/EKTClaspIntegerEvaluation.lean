import Proofs.EKTClaspTwistTransfer

/-!
# Integer transfer for EKT clasp words at parameter two

The two tangle boxes stay fixed. Their terminal weights have a common
denominator of `2^36`, and scaling each crossing by eight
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

private def scaledStraight : Sign → Int
  | .positive => 16
  | .negative => 4

private def scaledCap (s : Sign) (loops : Nat) : Int :=
  match s with
  | .positive => if loops = 0 then 4 else -17
  | .negative => if loops = 0 then 16 else -68

private theorem scaledStraight_cast (s : Sign) :
    (scaledStraight s : Rat) = (8 : Rat)*(2 : Rat)^s.exponent := by
  cases s <;> decide +kernel

private theorem scaledCap_cast (s : Sign) (m : Fin 14) (i : Fin 3) :
    (scaledCap s (Strands4.model.appendSmoothing m (i,true)).1 : Rat) =
      (8 : Rat)*(2 : Rat)^(-s.exponent)*TwoPassTrace.loopValue 2 ^
        (Strands4.model.appendSmoothing m (i,true)).1 := by
  have small : ∀ (m : Fin 14) (i : Fin 3), (Strands4.model.appendSmoothing m (i,true)).1 ≤ 1 := by
    decide +kernel
  let k := (Strands4.model.appendSmoothing m (i,true)).1
  have bound : k ≤ 1 := small m i
  have cases : k = 0 ∨ k = 1 := by omega
  change (scaledCap s k : Rat) = (8 : Rat)*(2 : Rat)^(-s.exponent)*TwoPassTrace.loopValue 2 ^ k
  rcases cases with h | h <;> rw [h] <;> cases s <;> decide +kernel

/-- The scaled integer crossing transfer on the fourteen boundary states. -/
def scaledClaspStep (c : Crossing 3) (tail : Array Int) : Array Int :=
  Array.ofFn fun m =>
    let (loops,target) := Strands4.model.appendSmoothing m (c.index,true)
    scaledStraight c.sign*tail[m.val]! + scaledCap c.sign loops*tail[target.val]!

/-- The scaled pairing from each incoming matching. -/
def scaledClaspVector (word : BraidWord 3) : Array Int := word.foldr scaledClaspStep terminal

private theorem lookup (f : Fin 14 → Int) (m : Fin 14) : (Array.ofFn f)[m.val]! = f m := by
  rw [getElem!_pos _ _ (by simp), Array.getElem_ofFn]

theorem scaledClaspVector_correct (word : BraidWord 3) (m : Fin 14) :
    ((scaledClaspVector word)[m.val]! : Rat) = (2 : Rat)^36 * (8 : Rat)^word.length *
      claspState 2 word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) m := by
  induction word generalizing m with
  | nil => simpa only [scaledClaspVector, List.foldr_nil, List.length_nil, Rat.pow_zero, Rat.mul_one]
      using terminal_cast m
  | cons c word ih =>
    let step := Strands4.model.appendSmoothing m (c.index,true)
    simp only [scaledClaspVector, List.foldr_cons, scaledClaspStep, lookup, claspState_cons]
    change ((scaledStraight c.sign * (scaledClaspVector word)[m.val]! +
        scaledCap c.sign step.1 * (scaledClaspVector word)[step.2.val]! : Int) : Rat) =
      (2 : Rat)^36 * (8 : Rat)^(word.length+1) *
        ((2 : Rat)^c.sign.exponent*claspState 2 word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) m +
          (2 : Rat)^(-c.sign.exponent)*TwoPassTrace.loopValue 2^step.1*
            claspState 2 word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) step.2)
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, ih m, ih step.2, Rat.pow_succ, scaledStraight_cast]
    have cap : (scaledCap c.sign step.1 : Rat) = (8 : Rat)*(2 : Rat)^(-c.sign.exponent)*
        TwoPassTrace.loopValue 2 ^ step.1 := scaledCap_cast c.sign m c.index
    rw [cap]
    grind

/-- Signed clasp evaluation at parameter two, scaled by `2^36 * 8^length`. -/
def scaledSignedClaspAtTwo (word : BraidWord 3) : Int :=
  (scaledClaspVector word)[Strands4.model.identity.val]!

theorem scaledSignedClaspAtTwo_correct (word : BraidWord 3) :
    (scaledSignedClaspAtTwo word : Rat) = (2 : Rat)^36 * (8 : Rat)^word.length *
      claspEvaluation 2 word tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) :=
  scaledClaspVector_correct word Strands4.model.identity

/-- Positive clasp evaluation at parameter two, scaled by `2^36 * 8^length`. -/
def scaledClaspAtTwo (word : List (Fin 3)) : Int := scaledSignedClaspAtTwo (word.map fun i => ⟨i,.positive⟩)

theorem scaledClaspAtTwo_correct (word : List (Fin 3)) :
    (scaledClaspAtTwo word : Rat) = (2 : Rat)^36 * (8 : Rat)^word.length *
      claspEvaluation 2 (word.map fun i => ⟨i,.positive⟩) tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) :=
  by simpa only [scaledClaspAtTwo, List.length_map] using
    scaledSignedClaspAtTwo_correct (word.map fun i => ⟨i,.positive⟩)

/-- A forward transfer row, with entries only for the states reached. -/
abbrev ScaledClaspRow := List (Fin 14 × Int)

def ScaledClaspRow.evaluate : ScaledClaspRow → Array Int → Int
  | [], _ => 0
  | (m,w) :: row, tail => w*tail[m.val]! + evaluate row tail

private def addWeight (m : Fin 14) (w : Int) : ScaledClaspRow → ScaledClaspRow
  | [] => [(m,w)]
  | (n,a) :: row => if n = m then (n,a+w) :: row else (n,a) :: addWeight m w row

private theorem addWeight_evaluate (row : ScaledClaspRow) (m : Fin 14) (w : Int) (tail : Array Int) :
    (addWeight m w row).evaluate tail = row.evaluate tail + w*tail[m.val]! := by
  induction row with
  | nil => simp [addWeight, ScaledClaspRow.evaluate]
  | cons pair row ih =>
    obtain ⟨n,a⟩ := pair
    by_cases same : n = m
    · subst n
      have added : addWeight m w ((m,a) :: row) = (m,a+w) :: row := by simp [addWeight]
      rw [added]
      simp only [ScaledClaspRow.evaluate]
      grind
    · simp only [addWeight, ite_eq_right same, ScaledClaspRow.evaluate, ih]
      grind

private def addCrossing (c : Crossing 3) (acc : ScaledClaspRow) (entry : Fin 14 × Int) : ScaledClaspRow :=
  let (m,w) := entry
  let (loops,target) := Strands4.model.appendSmoothing m (c.index,true)
  addWeight target (w*scaledCap c.sign loops) (addWeight m (w*scaledStraight c.sign) acc)

/-- Propagate a prefix row through one crossing. -/
def scaledClaspAdvance (row : ScaledClaspRow) (c : Crossing 3) : ScaledClaspRow :=
  row.foldl (addCrossing c) []

private theorem fold_addCrossing_evaluate (row acc : ScaledClaspRow) (c : Crossing 3) (tail : Array Int) :
    (row.foldl (addCrossing c) acc).evaluate tail =
      acc.evaluate tail + row.evaluate (scaledClaspStep c tail) := by
  induction row generalizing acc with
  | nil => simp [ScaledClaspRow.evaluate]
  | cons pair row ih =>
    obtain ⟨m,w⟩ := pair
    simp only [List.foldl_cons, ih, addCrossing, addWeight_evaluate, ScaledClaspRow.evaluate,
      scaledClaspStep, lookup]
    grind

theorem scaledClaspAdvance_evaluate (row : ScaledClaspRow) (c : Crossing 3) (tail : Array Int) :
    (scaledClaspAdvance row c).evaluate tail = row.evaluate (scaledClaspStep c tail) := by
  simpa only [scaledClaspAdvance, ScaledClaspRow.evaluate, Int.zero_add] using
    fold_addCrossing_evaluate row [] c tail

private theorem fold_advance_evaluate (word : BraidWord 3) (row : ScaledClaspRow) (tail : Array Int) :
    (word.foldl scaledClaspAdvance row).evaluate tail = row.evaluate (word.foldr scaledClaspStep tail) := by
  induction word generalizing row with
  | nil => rfl
  | cons c word ih => simp only [List.foldl_cons, ih, scaledClaspAdvance_evaluate, List.foldr_cons]

/-- Compute the forward functional of a fixed clasp prefix once. -/
def scaledClaspPrefix (word : BraidWord 3) : ScaledClaspRow :=
  word.foldl scaledClaspAdvance [(Strands4.model.identity,1)]

theorem scaledClaspPrefix_evaluate (front tail : BraidWord 3) :
    (scaledClaspPrefix front).evaluate (scaledClaspVector tail) = scaledSignedClaspAtTwo (front ++ tail) := by
  rw [scaledClaspPrefix, fold_advance_evaluate, scaledSignedClaspAtTwo]
  simp [ScaledClaspRow.evaluate, scaledClaspVector, List.foldr_append]

end Jones.EKT
