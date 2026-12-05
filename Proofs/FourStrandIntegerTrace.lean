import Proofs.FourStrandJonesTrace

/-!
# An integer test for unit Jones evaluation on four strands

At bracket parameter two, multiplying each Burau generator by sixteen
clears its denominator. The test only uses integer column updates.
-/

namespace Jones.TL₄

private abbrev Triple := Int × Int × Int
private abbrev Pair := Int × Int

private def row3 (u : Triple) (j : Fin 3) : Int :=
  if j = 0 then u.1 else if j = 1 then u.2.1 else u.2.2

private def row2 (u : Pair) : Pairing → Int
  | .parallel => u.1
  | .nested => u.2

private def advance3 (c : Crossing 3) (u : Triple) : Triple :=
  let (x,y,z) := u
  match c.sign with
  | .positive =>
    if c.index = 0 then (-x+16*y,16*y,16*z)
    else if c.index = 1 then (16*x,x-y+16*z,16*z)
    else (16*x,16*y,y-z)
  | .negative =>
    if c.index = 0 then (-256*x+256*y,16*y,16*z)
    else if c.index = 1 then (16*x,16*x-256*y+256*z,16*z)
    else (16*x,16*y,16*y-256*z)

private def advance2 (c : Crossing 3) (u : Pair) : Pair :=
  let (x,y) := u
  match c.sign with
  | .positive =>
    if c.index = 1 then (16*x,x-y) else (-x+16*y,16*y)
  | .negative =>
    if c.index = 1 then (16*x,16*x-256*y) else (-256*x+256*y,16*y)

private theorem advance3_correct (c : Crossing 3) (u : Triple) (v : Column3 Rat) (k : Rat)
    (previous : ∀ j, (row3 u j : Rat) = k*v j) (j : Fin 3) :
    (row3 (advance3 c u) j : Rat) =
      (16*k)*burauGenerator (1/16) 16 c v j := by
  obtain ⟨i,s⟩ := c
  obtain ⟨x,y,z⟩ := u
  have hx : (x : Rat) = k*v 0 := previous 0
  have hy : (y : Rat) = k*v 1 := previous 1
  have hz : (z : Rat) = k*v 2 := previous 2
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    cases s <;> simp [advance3,row3,burauGenerator,hx,hy,hz] <;> grind

private theorem advance2_correct (c : Crossing 3) (u : Pair) (v : Column2 Rat) (k : Rat)
    (previous : ∀ j, (row2 u j : Rat) = k*v j) (j : Pairing) :
    (row2 (advance2 c u) j : Rat) =
      (16*k)*burauGenerator2 (1/16) 16 (foldCrossing c) v j := by
  obtain ⟨i,s⟩ := c
  obtain ⟨x,y⟩ := u
  have hx : (x : Rat) = k*v .parallel := previous .parallel
  have hy : (y : Rat) = k*v .nested := previous .nested
  rcases fin_three i with rfl | rfl | rfl <;> cases j <;> cases s <;>
    simp [advance2,row2,burauGenerator2,foldCrossing,hx,hy] <;> grind

private theorem run3_correct (w : BraidWord 3) (u : Triple) (v : Column3 Rat)
    (base : ∀ j, (row3 u j : Rat) = v j) (j : Fin 3) :
    (row3 (w.foldr advance3 u) j : Rat) =
      (16 : Rat)^w.length * burauWord (1/16) 16 w v j := by
  induction w generalizing j with
  | nil => simpa [burauWord,Rat.pow_zero,Rat.one_mul] using base j
  | cons c w ih =>
    rw [List.foldr_cons,advance3_correct _ _ _ _ ih,burauWord,List.length_cons,Rat.pow_succ,Rat.mul_comm 16]

private theorem run2_correct (w : BraidWord 3) (u : Pair) (v : Column2 Rat)
    (base : ∀ j, (row2 u j : Rat) = v j) (j : Pairing) :
    (row2 (w.foldr advance2 u) j : Rat) =
      (16 : Rat)^w.length * foldedBurauWord (1/16) 16 w v j := by
  induction w generalizing j with
  | nil => simpa [foldedBurauWord,Rat.pow_zero,Rat.one_mul] using base j
  | cons c w ih =>
    rw [List.foldr_cons,advance2_correct _ _ _ _ ih,foldedBurauWord,List.length_cons,Rat.pow_succ,
      Rat.mul_comm 16]

private def trace3 (w : BraidWord 3) : Int :=
  (w.foldr advance3 (1,0,0)).1 + (w.foldr advance3 (0,1,0)).2.1 +
    (w.foldr advance3 (0,0,1)).2.2

private def trace2 (w : BraidWord 3) : Int :=
  (w.foldr advance2 (1,0)).1 + (w.foldr advance2 (0,1)).2

private theorem trace3_eq (w : BraidWord 3) : (trace3 w : Rat) =
    (16 : Rat)^w.length * standardBurauTrace (1/16) 16 w := by
  have base0 := run3_correct w (1,0,0) (supported 0 1) (by intro j; rcases fin_three j with rfl | rfl | rfl <;> rfl) 0
  have base1 := run3_correct w (0,1,0) (supported 1 1) (by intro j; rcases fin_three j with rfl | rfl | rfl <;> rfl) 1
  have base2 := run3_correct w (0,0,1) (supported 2 1) (by intro j; rcases fin_three j with rfl | rfl | rfl <;> rfl) 2
  change ((w.foldr advance3 (1,0,0)).1 : Rat) = _ at base0
  change ((w.foldr advance3 (0,1,0)).2.1 : Rat) = _ at base1
  change ((w.foldr advance3 (0,0,1)).2.2 : Rat) = _ at base2
  unfold trace3 standardBurauTrace
  simp only [Rat.intCast_add]
  grind

private theorem trace2_eq (w : BraidWord 3) : (trace2 w : Rat) =
    (16 : Rat)^w.length * foldedBurauTrace (1/16) 16 w := by
  have base0 := run2_correct w (1,0) (supported .parallel 1) (by intro j; cases j <;> rfl) .parallel
  have base1 := run2_correct w (0,1) (supported .nested 1) (by intro j; cases j <;> rfl) .nested
  simp only [row2] at base0 base1
  unfold trace2 foldedBurauTrace
  simp only [Rat.intCast_add]
  grind

private def denominator (w : BraidWord 3) : Int :=
  (w.map fun c => match c.sign with | .positive => -64 | .negative => -4).prod

private def twist (w : BraidWord 3) : Rat :=
  (if writhe w % 2 = 0 then 1 else -1) * (2 : Rat)^(-2*writhe w)

private theorem twist_cons (c : Crossing 3) (w : BraidWord 3) :
    twist (c :: w) = (match c.sign with | .positive => (-1/4 : Rat) | .negative => -4) * twist w := by
  have h : writhe (c :: w) = c.sign.exponent + writhe w := rfl
  unfold twist
  rw [h,Int.mul_add,Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
  have scale : (2 : Rat)^(-2*c.sign.exponent) =
      (match c.sign with | .positive => (1/4 : Rat) | .negative => 4) := by
    cases c.sign <;> decide +kernel
  have opposite : (c.sign.exponent + writhe w) % 2 = 0 ↔ writhe w % 2 ≠ 0 := by
    cases c.sign <;> simp [Sign.exponent] <;> omega
  rw [scale]
  simp only [opposite]
  by_cases hw : writhe w % 2 = 0 <;> cases c.sign <;> simp [hw] <;> grind

private theorem denominator_correct (w : BraidWord 3) :
    (denominator w : Rat) * twist w = (16 : Rat)^w.length := by
  induction w with
  | nil => decide +kernel
  | cons c w ih =>
    rw [twist_cons,List.length_cons,Rat.pow_succ]
    cases hs : c.sign
    · have step : denominator (c :: w) = -64 * denominator w := by simp [denominator,hs]
      rw [step,Rat.intCast_mul]
      grind
    · have step : denominator (c :: w) = -4 * denominator w := by simp [denominator,hs]
      rw [step,Rat.intCast_mul]
      grind

/-- Check the loop-weighted normalized Jones evaluation at two by clearing
all denominators in the two Burau trace blocks. -/
def unitAtTwo (w : BraidWord 3) : Bool :=
  69905 * (16 : Int)^w.length + 4368 * trace3 w + 256 * trace2 w == -1088 * denominator w

/-- Unit Jones coefficients pass the integer trace test. -/
theorem unitAtTwo_of_unit (w : BraidWord 3) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    unitAtTwo w = true := by
  have rational := unitJones_trace_constraint 2 (by decide) w unit
  have equation : (-17/4 : Rat) = twist w *
      (69905/256 + (273/16)*standardBurauTrace (1/16) 16 w + foldedBurauTrace (1/16) 16 w) := by
    rw [show loopValue 2 = (-17/4 : Rat) by decide +kernel,
      show (2 : Rat)^(-4 : Int) = 1/16 by decide +kernel,
      show (2 : Rat)^(4 : Int) = 16 by decide +kernel] at rational
    have constant : (-17/4 : Rat)^4 - 3*(-17/4 : Rat)^2 + 1 = 69905/256 := by decide +kernel
    have weight : (-17/4 : Rat)^2 - 1 = 273/16 := by decide +kernel
    rw [constant,weight] at rational
    by_cases hw : writhe w % 2 = 0 <;> simpa [twist,parity,hw] using rational
  have clear := congrArg (fun x : Rat => 256 * (denominator w : Rat) * x) equation
  change _ = 256 * (denominator w : Rat) * (twist w *
      (69905/256 + (273/16)*standardBurauTrace (1/16) 16 w + foldedBurauTrace (1/16) 16 w)) at clear
  apply beq_iff_eq.mpr
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,trace3_eq,trace2_eq]
  have factor := denominator_correct w
  grind

end Jones.TL₄
