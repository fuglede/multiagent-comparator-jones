import Proofs.FourColumnMinors
import Proofs.MatchingJonesEvaluation

/-! Evaluate the single-loop matching trace through the exterior operator
table, working modulo seventeen. -/

namespace Jones.BoundaryMatchingTransfer.Strands5.Exterior

private def linear (p q : Int) (a b : Matrix) : Matrix := fun r s => p*a r s + q*b r s

private theorem cup_linear (p q : Int) (a b : Matrix) (i : Fin 4) :
    cup (linear p q a b) i = linear p q (cup a i) (cup b i) := by
  funext r s
  simp only [cup,linear]
  split <;> (try split) <;> (try split) <;> grind

private abbrev Congruent (a b : Matrix) : Prop := ∀ r s, a r s % 17 = b r s % 17

private theorem linear_mod (p q x x' y y' : Int) (h : x % 17 = x' % 17)
    (k : y % 17 = y' % 17) : (p*x + q*y) % 17 = (p*x' + q*y') % 17 := by
  rw [Int.add_emod,Int.mul_emod p x,Int.mul_emod q y,h,k]
  rw [← Int.mul_emod,← Int.mul_emod,← Int.add_emod]

private theorem linear_congr (p q : Int) {a b c d : Matrix}
    (h : Congruent a b) (k : Congruent c d) : Congruent (linear p q a c) (linear p q b d) := by
  intro r s
  exact linear_mod p q _ _ _ _ (h r s) (k r s)

private theorem cup_congr {a b : Matrix} (h : Congruent a b) (i : Fin 4) :
    Congruent (cup a i) (cup b i) := by
  intro r s
  simp only [cup]
  have next := h r (replaceBit s (i.val+1) i.val)
  have prev := h r (replaceBit s (i.val-1) i.val)
  split
  · rfl
  · split <;> split
    · simpa only [Int.sub_eq_add_neg,Int.neg_mul] using linear_mod 4 (-4) _ _ _ _ next prev
    · simpa only [Int.sub_zero,Int.zero_mul,Int.add_zero] using linear_mod 4 0 _ _ 0 0 next rfl
    · simpa only [Int.zero_sub,Int.zero_mul,Int.zero_add,Int.neg_mul] using
        linear_mod 0 (-4) 0 0 _ _ rfl prev
    · rfl

private def wordStep (a : Matrix) (c : Crossing 4) : Matrix :=
  linear 16 (singleLoopWeight c.sign) a (cup a c.index)

private def wordMatrix (a : Matrix) (w : BraidWord 4) : Matrix :=
  w.foldl wordStep a

private theorem wordMatrix_linear (p q : Int) (a b : Matrix) (w : BraidWord 4) :
    wordMatrix (linear p q a b) w = linear p q (wordMatrix a w) (wordMatrix b w) := by
  induction w generalizing a b with
  | nil => rfl
  | cons c w ih =>
    have step : wordStep (linear p q a b) c = linear p q (wordStep a c) (wordStep b c) := by
      unfold wordStep
      rw [cup_linear]
      funext r s
      simp only [linear]
      grind
    simp only [wordMatrix,List.foldl_cons]
    rw [step]
    exact ih _ _

private theorem wordMatrix_congr {a b : Matrix} (h : Congruent a b) (w : BraidWord 4) :
    Congruent (wordMatrix a w) (wordMatrix b w) := by
  induction w generalizing a b with
  | nil => exact h
  | cons c w ih =>
    exact ih (linear_congr _ _ h (cup_congr h c.index))

private theorem supertrace_linear (p q : Int) (a b : Matrix) :
    supertrace (linear p q a b) = p * supertrace a + q * supertrace b := by
  unfold supertrace
  generalize List.finRange 16 = indices
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.map_cons,List.sum_cons,linear] at *
    grind

private theorem supertrace_congr {a b : Matrix} (h : Congruent a b) :
    supertrace a % 17 = supertrace b % 17 := by
  unfold supertrace
  generalize List.finRange 16 = indices
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [List.map_cons,List.sum_cons]
    simpa only [Int.one_mul] using
      linear_mod (if ((List.range 4).countP i.val.testBit) % 2 = 0 then 1 else -1) 1 _ _ _ _
        (h i i) ih

private theorem zero_matrix (w : BraidWord 4) : wordMatrix (fun _ _ => 0) w = fun _ _ => 0 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have step : wordStep (fun _ _ => 0) c = fun _ _ => 0 := by
      funext r s
      simp [wordStep,linear,cup]
    simp only [wordMatrix,List.foldl_cons]
    rw [step]
    exact ih

private theorem zero_trace : supertrace (fun _ _ => 0) = 0 := by
  unfold supertrace
  simp only [Int.mul_zero]
  generalize List.finRange 16 = indices
  induction indices <;> simp [*]

/-- The state operator recurrence reproduces the single-loop matching
evaluation modulo seventeen. -/
theorem exterior_matches (w : BraidWord 4) (m : Fin 42) :
    supertrace (wordMatrix (stateMatrix m) w) % 17 =
      singleLoopEntry model w m % 17 := by
  induction w generalizing m with
  | nil =>
    rw [singleLoopEntry_nil]
    change supertrace (stateMatrix m) % 17 = _
    rw [stateMatrix_supertrace]
    split <;> decide +kernel
  | cons c w ih =>
    let loops := (model.appendSmoothing m (c.index,true)).1
    let target := (model.appendSmoothing m (c.index,true)).2
    let next : Matrix := if loops = 0 then stateMatrix target else fun _ _ => 0
    have cupNext : Congruent (cup (stateMatrix m) c.index) next := by
      intro r s
      rw [stateMatrix_append]
      by_cases h : loops = 0
      · change (if loops = 0 then stateMatrix target r s else 0) = next r s % 17
        simp only [next,h,ite_true,stateMatrix_mod]
      · change (if loops = 0 then stateMatrix target r s else 0) = next r s % 17
        simp [next,h]
    have stateStep : Congruent (wordStep (stateMatrix m) c)
        (linear 16 (singleLoopWeight c.sign) (stateMatrix m) next) :=
      linear_congr _ _ (fun _ _ => rfl) cupNext
    change supertrace (wordMatrix (wordStep (stateMatrix m) c) w) % 17 = _
    rw [supertrace_congr (wordMatrix_congr stateStep w),wordMatrix_linear,supertrace_linear,
      singleLoopEntry_cons]
    by_cases h : loops = 0
    · have h' : (model.appendSmoothing m (c.index,true)).1 = 0 := h
      simp only [h',ite_true,next,h]
      exact linear_mod 16 (singleLoopWeight c.sign) _ _ _ _ (ih m) (ih target)
    · have h' : (model.appendSmoothing m (c.index,true)).1 ≠ 0 := h
      simp only [h',ite_false,next,h,zero_matrix,zero_trace,Int.mul_zero,Int.add_zero]
      simpa only [Int.zero_mul,Int.add_zero] using linear_mod 16 0 _ _ 0 0 (ih m) rfl

/-- An executable version of the single-loop test using exterior operators. -/
def exteriorTest (w : BraidWord 4) : Bool :=
  checkSingleLoop w (supertrace (wordMatrix identity w))

theorem exteriorTest_eq (w : BraidWord 4) :
    exteriorTest w = unitAtTwoMod17 model w := by
  unfold exteriorTest unitAtTwoMod17 checkSingleLoop
  rw [← stateMatrix_identity,exterior_matches]

private theorem closes_positive (m : Fin 42) : 0 < model.closes m := by
  have check : ((List.finRange 42).all fun p => decide (0 < model.closes p)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check _ (List.mem_finRange m))

/-- The exterior-operator test is necessary for unit Jones coefficients. -/
theorem exteriorTest_of_unit (w : BraidWord 4) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    exteriorTest w = true := by
  rw [exteriorTest_eq]
  exact unitAtTwoMod17_of_unitAtTwo model closes_positive loops_le_one w
    (unitAtTwo_of_unit model vertical closes_le loops_le_one w unit)

private def scale (k : Int) (a : Matrix) : Matrix := fun r s => k * a r s

private theorem scale_one (a : Matrix) : scale 1 a = a := by
  funext r s
  exact Int.one_mul _

private theorem cup_scale (k : Int) (a : Matrix) (i : Fin 4) :
    cup (scale k a) i = scale k (cup a i) := by
  have asLinear (b : Matrix) : scale k b = linear k 0 b b := by
    funext r s
    simp [scale,linear]
  simp only [asLinear,cup_linear]

private theorem supertrace_scale (k : Int) (a : Matrix) :
    supertrace (scale k a) = k * supertrace a := by
  have eq : scale k a = linear k 0 a a := by
    funext r s
    simp [scale,linear]
  rw [eq,supertrace_linear,Int.zero_mul,Int.add_zero]

private def burauStep (a : FourMatrix) (c : Crossing 4) : FourMatrix :=
  columnStep a c.index c.sign.exponent

private def burauMatrix (a : FourMatrix) (w : BraidWord 4) : FourMatrix :=
  w.foldl burauStep a

private theorem compound_step (a : FourMatrix) (c : Crossing 4) (k : Int) :
    Congruent (wordStep (scale k (compound a)) c) (scale (16*k) (compound (burauStep a c))) := by
  intro r s
  unfold wordStep
  rw [cup_scale]
  obtain ⟨i,sign⟩ := c
  have deriv := compound_columnStep a i sign.exponent r s
  cases sign
  · have eq : 16 * (k * compound a r s) + 4 * (k * cup (compound a) i r s) =
        (16*k) * compound (columnStep a i 1) r s := by
      change 4 * compound (columnStep a i 1) r s =
        4 * compound a r s + 1 * cup (compound a) i r s at deriv
      grind
    exact congrArg (· % 17) eq
  · have eq : 16 * (k * compound a r s) + 64 * (k * cup (compound a) i r s) =
        (16*k) * compound (columnStep a i (-1)) r s + 17 * (4 * (k * cup (compound a) i r s)) := by
      change 4 * compound (columnStep a i (-1)) r s =
        4 * compound a r s + (-1) * cup (compound a) i r s at deriv
      grind
    change (16 * (k * compound a r s) + 64 * (k * cup (compound a) i r s)) % 17 =
      ((16*k) * compound (columnStep a i (-1)) r s) % 17
    rw [eq,Int.add_mul_emod_self_left]

private theorem word_compound (a : FourMatrix) (w : BraidWord 4) (k : Int) :
    Congruent (wordMatrix (scale k (compound a)) w)
      (scale ((16 : Int)^w.length*k) (compound (burauMatrix a w))) := by
  induction w generalizing a k with
  | nil => simp [Congruent,wordMatrix,burauMatrix]
  | cons c w ih =>
    intro r s
    have first := wordMatrix_congr (compound_step a c k) w r s
    have next := ih (burauStep a c) (16*k) r s
    have power : (16 : Int)^w.length*(16*k) = 16^(w.length+1)*k := by
      rw [Int.pow_succ,Int.mul_assoc]
    simpa only [wordMatrix,burauMatrix,List.foldl_cons,List.length_cons,power] using first.trans next

private theorem trace_determinant (w : BraidWord 4) :
    supertrace (wordMatrix identity w) % 17 =
      ((16 : Int)^w.length * determinantDifference (burauMatrix identityFour w)) % 17 := by
  have congruence : Congruent (wordMatrix identity w)
      (scale ((16 : Int)^w.length) (compound (burauMatrix identityFour w))) := by
    simpa only [compound_identityFour,scale_one,Int.mul_one] using word_compound identityFour w 1
  rw [supertrace_congr congruence,supertrace_scale,supertrace_compound]

private abbrev FourRow := Int × Int × Int × Int

private def readColumn (row : FourRow) (j : Fin 4) : Int :=
  if j = 0 then row.1 else if j = 1 then row.2.1 else if j = 2 then row.2.2.1 else row.2.2.2

private def rowStep (row : FourRow) (c : Crossing 4) : FourRow :=
  let (x,y,z,u) := row
  let t := c.sign.exponent
  if c.index = 0 then (x,y+t*x,z,u)
  else if c.index = 1 then (x-t*y,y,z+t*y,u)
  else if c.index = 2 then (x,y-t*z,z,u+t*z)
  else (x,y,z-t*u,u)

private def extractRow (a : FourMatrix) (r : Fin 4) : FourRow := (a r 0,a r 1,a r 2,a r 3)

private theorem column_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have size := i.isLt
  simp only [← Fin.val_inj]
  omega

@[local simp] private theorem valFourZero : (0 : Fin 4).val = 0 := rfl
@[local simp] private theorem valFourOne : (1 : Fin 4).val = 1 := rfl
@[local simp] private theorem valFourTwo : (2 : Fin 4).val = 2 := rfl
@[local simp] private theorem valFourThree : (3 : Fin 4).val = 3 := rfl

private theorem extractRow_step (a : FourMatrix) (r : Fin 4) (c : Crossing 4) :
    extractRow (burauStep a c) r = rowStep (extractRow a r) c := by
  obtain ⟨i,t⟩ := c
  rcases column_cases i with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [extractRow,burauStep,columnStep,rowStep]

private theorem readColumn_extract (a : FourMatrix) (r j : Fin 4) :
    readColumn (extractRow a r) j = a r j := by
  rcases column_cases j with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [readColumn,extractRow]

private theorem burauMatrix_row (a : FourMatrix) (r j : Fin 4) (w : BraidWord 4) :
    burauMatrix a w r j = readColumn (w.foldl rowStep (extractRow a r)) j := by
  induction w generalizing a with
  | nil => exact (readColumn_extract _ _ _).symm
  | cons c w ih =>
    simp only [burauMatrix,List.foldl_cons]
    have row := ih (burauStep a c)
    exact row.trans (by rw [extractRow_step])

private def burauRows (w : BraidWord 4) : FourMatrix := fun r j =>
  readColumn (w.foldl rowStep (extractRow identityFour r)) j

private theorem burauRows_eq (w : BraidWord 4) : burauRows w = burauMatrix identityFour w := by
  funext r j
  exact (burauMatrix_row _ _ _ _).symm

/-- The modulo-seventeen Jones test using the determinant of one minus
the reduced Burau matrix at parameter minus one. -/
def determinantTest (w : BraidWord 4) : Bool :=
  checkSingleLoop w ((16 : Int)^w.length * determinantDifference (burauRows w))

theorem determinantTest_eq (w : BraidWord 4) : determinantTest w = exteriorTest w := by
  rw [determinantTest,exteriorTest,burauRows_eq,checkSingleLoop,checkSingleLoop,trace_determinant]

theorem determinantTest_of_unitAtTwo (w : BraidWord 4) (unit : unitAtTwo model w = true) :
    determinantTest w = true := by
  rw [determinantTest_eq,exteriorTest_eq]
  exact unitAtTwoMod17_of_unitAtTwo model closes_positive loops_le_one w unit

theorem determinantTest_of_unit (w : BraidWord 4) (unit : jonesCoefficient ⟨4,w⟩ = oneCoefficient) :
    determinantTest w = true :=
  determinantTest_of_unitAtTwo w (unitAtTwo_of_unit model vertical closes_le loops_le_one w unit)

end Jones.BoundaryMatchingTransfer.Strands5.Exterior
