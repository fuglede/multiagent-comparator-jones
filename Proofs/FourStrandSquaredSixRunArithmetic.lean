import Proofs.FourStrandSquaredSixRuns

/-!
# Arithmetic constraints on six forward squared runs

For positive generator totals, the area and derivative equations exclude
several sign and short-run patterns independently of the run lengths.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- The area equation converts the derivative comparison to its form with
opposite endpoints. -/
theorem forwardSix_comparison_opposite (a b c d e f : Int)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (comparison : a*a*b*(b+d+f)=(a+c)*e*d*f) :
    f*f*e*(a+c+e)=a*b*c*(d+f) := by
  have identity : a*a*b*(b+d+f)-(a+c)*e*d*f-(f*f*e*(a+c+e)-a*b*c*(d+f)) =
      (a*b-e*f)*(a*b+(a+c)*d+(a+c+e)*f) := by grind only
  rw [comparison,area,Int.mul_zero] at identity
  omega

private def polynomial (x : Int) (coefficients : List Nat) : Int :=
  coefficients.foldr (fun (c : Nat) rest => (c:Int)+x*rest) 0

private theorem polynomial_nonnegative {x : Int} (hx : 0 ≤ x) (coefficients : List Nat) :
    0 ≤ polynomial x coefficients := by
  induction coefficients with
  | nil => exact Int.le_refl 0
  | cons c tail ih =>
    exact Int.add_nonneg (Int.natCast_nonneg c) (Int.mul_nonneg hx ih)

private theorem polynomial_positive {x : Int} (hx : 0 ≤ x) {c : Nat} (hc : 0 < c) (tail : List Nat) :
    0 < polynomial x (c::tail) :=
  Int.add_pos_of_pos_of_nonneg (show 0 < (c:Int) by omega) (Int.mul_nonneg hx (polynomial_nonnegative hx tail))

private theorem oppositeUnitRuns_first_zero (x t : Int) (hx : 0 < x) (ht : 0 ≤ t) :
    let p := t+3
    let a := -(x+p*(t+1))
    let d := x+t+1
    a*a*(t+2)=p*d*x → forwardSixSecondCore a 1 (p-a) d (p-1) 0 ≠ 0 := by
  dsimp only
  intro comparison core
  let p := t+3
  let a := -(x+p*(t+1))
  let d := x+t+1
  let u := [540,2820,5587,5622,3169,1014,172,12]
  let v := [288,1200,1560,900,240,24]
  have identity : forwardSixSecondCore a 1 (p-a) d (p-1) 0 +
      (18+48*t+12*t*t)*(a*a*(t+2)-p*d*x) = polynomial t u+x*polynomial t v := by
    simp [a,p,d,u,v,polynomial,forwardSixSecondCore]
    grind only
  change a*a*(t+2)=p*d*x at comparison
  change forwardSixSecondCore a 1 (p-a) d (p-1) 0 = 0 at core
  rw [comparison,core] at identity
  simp at identity
  have pos : 0 < polynomial t u+x*polynomial t v :=
    Int.add_pos_of_pos_of_nonneg (polynomial_positive ht (by decide : 0 < 540) _)
      (Int.mul_nonneg (Int.le_of_lt hx) (polynomial_nonnegative ht v))
  omega

private theorem oppositeUnitRuns_first_one (x t : Int) (hx : 0 < x) (ht : 0 ≤ t) :
    let p := t+4
    let a := -(x+p*(t+1))
    let d := x+t+1
    a*a*(t+2)=p*d*x → forwardSixSecondCore a 1 (p-a) d (p-1) 1 ≠ 0 := by
  dsimp only
  intro comparison core
  let p := t+4
  let a := -(x+p*(t+1))
  let d := x+t+1
  let u := [2160,9060,14858,12438,5810,1530,212,12]
  let v := [900,2910,3030,1404,300,24]
  have identity : 2*forwardSixSecondCore a 1 (p-a) d (p-1) 1 +
      (30+60*t+12*t*t)*(a*a*(t+2)-p*d*x) = polynomial t u+x*polynomial t v := by
    simp [a,p,d,u,v,polynomial,forwardSixSecondCore]
    grind only
  change a*a*(t+2)=p*d*x at comparison
  change forwardSixSecondCore a 1 (p-a) d (p-1) 1 = 0 at core
  rw [comparison,core] at identity
  simp at identity
  have pos : 0 < polynomial t u+x*polynomial t v :=
    Int.add_pos_of_pos_of_nonneg (polynomial_positive ht (by decide : 0 < 2160) _)
      (Int.mul_nonneg (Int.le_of_lt hx) (polynomial_nonnegative ht v))
  omega

private theorem oppositeUnitRuns_second_zero (x t : Int) (hx : 0 < x) (ht : 0 ≤ t) :
    let p := t+1
    let a := -x
    let f := x+p*(t+3)
    let d := f+t+3
    a*a*(t+2)=p*d*f → forwardSixSecondCore a (-1) (p-a) d (p+1) 0 ≠ 0 := by
  dsimp only
  intro comparison core
  let p := t+1
  let a := -x
  let f := x+p*(t+3)
  let d := f+t+3
  let u := [900,3804,6613,6138,3295,1026,172,12]
  let v := [480,1488,1704,924,240,24]
  have identity : forwardSixSecondCore a (-1) (p-a) d (p+1) 0 -
      (30+48*t+12*t*t)*(a*a*(t+2)-p*d*f) = polynomial t u+x*polynomial t v := by
    simp [a,p,d,f,u,v,polynomial,forwardSixSecondCore]
    grind only
  change a*a*(t+2)=p*d*f at comparison
  change forwardSixSecondCore a (-1) (p-a) d (p+1) 0 = 0 at core
  rw [comparison,core] at identity
  simp at identity
  have pos : 0 < polynomial t u+x*polynomial t v :=
    Int.add_pos_of_pos_of_nonneg (polynomial_positive ht (by decide : 0 < 900) _)
      (Int.mul_nonneg (Int.le_of_lt hx) (polynomial_nonnegative ht v))
  omega

private theorem second_one_fifth_neg_one (a c d f : Int) (hf : f < 0)
    (totalPos : 0 < 1+d+f) (difference : a+c-1-(1+d+f)=0 ∨ a+c-1-(1+d+f)=1)
    (area : a+(a+c)*d+(a+c-1)*f=0)
    (comparison : a*a*(1+d+f)=(a+c)*(-1)*d*f)
    (core : forwardSixSecondCore a 1 c d (a+c-1) (a+c-1-(1+d+f))=0) : False := by
  let x := -f
  let q := d+f
  let p := a+c
  let z := p-1-(1+q)
  have xpos : 0 < x := by dsimp [x]; omega
  have qnonneg : 0 ≤ q := by dsimp [q]; omega
  have deq : d = x+q := by dsimp [x,q]; omega
  have peq : p = q+z+2 := by dsimp [z]; omega
  have aeq : a = -(x+p*q) := by dsimp [x,p,q]; grind only
  have ceq : c = p-a := by dsimp [p]; omega
  have cmp : a*a*(q+1) = p*d*x := by dsimp [q,p,x]; grind only
  have zEq : z=a+c-1-(1+d+f) := by dsimp [z,p,q]; omega
  rw [← zEq] at core difference
  change forwardSixSecondCore a 1 c d (p-1) z = 0 at core
  change z=0 ∨ z=1 at difference
  by_cases zero : q = 0
  · have aNeg : a = -x := by rw [zero,Int.mul_zero,Int.add_zero] at aeq; exact aeq
    have dEq : d = x := by rw [zero,Int.add_zero] at deq; exact deq
    have cmp' : x*x = p*(x*x) := by rw [zero,aNeg,dEq] at cmp; grind only
    have oneLess : 1 < p := by rcases difference with hz | hz <;> omega
    have pos := Int.mul_pos xpos xpos
    have strict := Int.mul_lt_mul_of_pos_right oneLess pos
    omega
  · let t := q-1
    have ht : 0 ≤ t := by dsimp [t]; omega
    have tq : q = t+1 := by dsimp [t]; omega
    rw [ceq,aeq,deq,tq] at core
    rw [aeq,deq,tq] at cmp
    rcases difference with hz | hz
    · have hp : p = t+3 := by omega
      rw [hp,hz] at core
      rw [hp] at cmp
      have cmp' : (-(x+(t+3)*(t+1)))*(-(x+(t+3)*(t+1)))*(t+2)=(t+3)*(x+t+1)*x := by
        simpa [Int.add_assoc] using cmp
      exact oppositeUnitRuns_first_zero x t xpos ht cmp' (by simpa [Int.add_assoc] using core)
    · have hp : p = t+4 := by omega
      rw [hp,hz] at core
      rw [hp] at cmp
      have cmp' : (-(x+(t+4)*(t+1)))*(-(x+(t+4)*(t+1)))*(t+2)=(t+4)*(x+t+1)*x := by
        simpa [Int.add_assoc] using cmp
      exact oppositeUnitRuns_first_one x t xpos ht cmp' (by simpa [Int.add_assoc] using core)

private theorem second_neg_one_fifth_one (a c d f : Int) (ha : a < 0) (hd : 0 < d) (hf : f < 0)
    (totalPos : 0 < -1+d+f) (difference : a+c+1-(-1+d+f)=0 ∨ a+c+1-(-1+d+f)=1)
    (area : -a+(a+c)*d+(a+c+1)*f=0)
    (comparison : -(a*a*(-1+d+f))=(a+c)*d*f)
    (core : forwardSixSecondCore a (-1) c d (a+c+1) (a+c+1-(-1+d+f))=0) : False := by
  let x := -a
  let y := -f
  let q := d+f
  let p := a+c
  let z := p+1-(q-1)
  have xpos : 0 < x := by dsimp [x]; omega
  have ypos : 0 < y := by dsimp [y]; omega
  have qpos : 1 < q := by dsimp [q]; omega
  have cmp : a*a*(q-1) = p*d*y := by dsimp [q,p,y]; grind only
  have changeSign : x*x*(q-1)=p*d*y := by rw [← cmp]; dsimp [x]; grind only
  have ppos : 0 < p := by
    have positive : 0 < p*d*y := by rw [← changeSign]; exact Int.mul_pos (Int.mul_pos xpos xpos) (by omega)
    exact Int.pos_of_mul_pos_left (Int.pos_of_mul_pos_left positive (by omega)) (by omega)
  have deq : d = y+q := by dsimp [y,q]; omega
  have feq : y = x+p*q := by dsimp [y,x,p,q]; grind only
  have aeq : a = -x := by dsimp [x]; omega
  have ceq : c = p-a := by dsimp [p]; omega
  have peq : p = q+z-2 := by dsimp [z]; omega
  have zEq : z=a+c+1-(-1+d+f) := by dsimp [z,p,q]; omega
  rw [← zEq] at core difference
  change forwardSixSecondCore a (-1) c d (p+1) z = 0 at core
  change z=0 ∨ z=1 at difference
  rcases difference with hz | hz
  · let t := q-3
    have ht : 0 ≤ t := by dsimp [t]; omega
    have tq : q=t+3 := by dsimp [t]; omega
    have hp : p=t+1 := by omega
    rw [ceq,aeq,deq,feq,tq,hp,hz] at core
    rw [aeq,deq,feq,tq,hp] at cmp
    rw [show t+3-1=t+2 by omega] at cmp
    exact oppositeUnitRuns_second_zero x t xpos ht (by simpa [Int.add_assoc] using cmp)
      (by simpa [Int.add_assoc] using core)
  · have hp : p = q-1 := by omega
    have xy : x < y := by
      have positive := Int.mul_pos ppos (show 0 < q by omega)
      omega
    have xd : x < d := by omega
    have greater : x*x < d*y := Int.lt_of_lt_of_le
      (Int.mul_lt_mul_of_pos_right xd xpos) (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt xy) (by omega))
    have gt := Int.mul_lt_mul_of_pos_left greater ppos
    rw [← hp] at changeSign
    have rearrange : p*(x*x)=p*(d*y) := by grind only
    omega

private theorem second_and_fifth_one (a c d f : Int) (ha : a ≠ 0) (hd : d*f < 0)
    (firstPos : 0 < a+c+1) (secondPos : 0 < 1+d+f)
    (comparison : a*a*(1+d+f)=(a+c)*d*f) : False := by
  have square : 0 < a*a := by
    rcases Int.lt_trichotomy a 0 with neg | zero | pos
    · have h := Int.mul_pos (Int.neg_pos_of_neg neg) (Int.neg_pos_of_neg neg)
      rw [Int.neg_mul_neg] at h
      exact h
    · exact False.elim (ha zero)
    · exact Int.mul_pos pos pos
  have lhs := Int.mul_pos square secondPos
  have rhs : (a+c)*d*f ≤ 0 := by
    rw [Int.mul_assoc]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (Int.le_of_lt hd)
  omega

private theorem second_one_fifth_neg_one_last_pos (a c d f : Int) (ha : 0 < a)
    (secondPos : 0 < 1+d+f) (difference : 1+d+f ≤ a+c-1)
    (area : a+(a+c)*d+(a+c-1)*f=0)
    (comparison : a*a*(1+d+f)=(a+c)*(-1)*d*f) : False := by
  let p := a+c
  let q := d+f
  let y := -d
  have ppos : 1 < p := by dsimp [p]; omega
  have qnonneg : 0 ≤ q := by dsimp [q]; omega
  have feq : f = a+p*q := by dsimp [p,q]; grind only
  have yeq : y = a+(p-1)*q := by dsimp [y,p,q]; grind only
  have fge : a ≤ f := by rw [feq]; have := Int.mul_nonneg (show 0 ≤ p by omega) qnonneg; omega
  have yge : a ≤ y := by rw [yeq]; have := Int.mul_nonneg (show 0 ≤ p-1 by omega) qnonneg; omega
  have cube : a*a*(q+1) < a*a*p := Int.mul_lt_mul_of_pos_left (by dsimp [p,q]; omega) (Int.mul_pos ha ha)
  have prod : a*a*p ≤ p*y*f := by
    have bound := Int.mul_le_mul yge fge (Int.le_of_lt ha) (show 0 ≤ y by omega)
    have scaled := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ p by omega)
    simpa [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using scaled
  have cmp : a*a*(q+1)=p*y*f := by dsimp [p,q,y]; grind only
  omega

private theorem third_and_fifth_neg_one (a b d f : Int) (ha : 2 < a) (hb : 0 < b) (hf : 0 < f)
    (difference : b+d+f ≤ a-2)
    (area : a*b+(a-1)*d+(a-2)*f=0)
    (comparison : a*a*b*(b+d+f)=(a-1)*(-1)*d*f)
    (opposite : -(f*f*(a-2))=a*b*(-1)*(d+f)) : False := by
  let p := a-1
  let q := d+f
  let y := -d
  let u := a*b
  have upos : 0 < u := Int.mul_pos (by omega) hb
  have qpos : 0 < q := by
    have qeq : u*q=f*f*(a-2) := by dsimp [u,q]; grind only
    have pos : 0 < u*q := by rw [qeq]; exact Int.mul_pos (Int.mul_pos hf hf) (by omega)
    exact Int.pos_of_mul_pos_right pos upos
  have feq : f = u+p*q := by dsimp [u,p,q]; grind only
  have yeq : y = u+(p-1)*q := by dsimp [y,u,p,q]; grind only
  have fge : u ≤ f := by rw [feq]; have := Int.mul_pos (show 0 < p by dsimp [p]; omega) qpos; omega
  have yge : u ≤ y := by rw [yeq]; have := Int.mul_pos (show 0 < p-1 by dsimp [p]; omega) qpos; omega
  have ale : a ≤ u := by
    have bound := Int.mul_le_mul_of_nonneg_left (show 1 ≤ b by omega) (show 0 ≤ a by omega)
    simpa [u] using bound
  have qlt : b+d+f < p := by dsimp [p]; omega
  have left : a*u*(b+d+f) < a*u*p := Int.mul_lt_mul_of_pos_left qlt (Int.mul_pos (by omega) upos)
  have right : a*u*p ≤ p*y*f := by
    have bound := Int.mul_le_mul (Int.le_trans ale yge) fge (Int.le_of_lt upos) (show 0 ≤ y by omega)
    have scaled := Int.mul_le_mul_of_nonneg_left bound (show 0 ≤ p by dsimp [p]; omega)
    simpa [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using scaled
  have cmp : a*u*(b+d+f)=p*y*f := calc
    _ = a*a*b*(b+d+f) := by dsimp [u]; grind only
    _ = (a-1)*(-1)*d*f := comparison
    _ = _ := by dsimp [p,y]; grind only
  omega

private theorem second_neg_one_fifth_one_last_pos (a c d f : Int) (ha : 0 < a) (hd : d < 0) (hf : 0 < f)
    (secondPos : 0 < -1+d+f) (difference : a+c+1 ≤ (-1+d+f)+1)
    (area : -a+(a+c)*d+(a+c+1)*f=0)
    (comparison : -(a*a*(-1+d+f))=(a+c)*d*f) : False := by
  let p := a+c
  let q := d+f
  let y := -d
  have cmp : a*a*(q-1)=p*(y*f) := by dsimp [p,q,y]; grind only
  have ppos : 0 < p := by
    have lhs : 0 < a*a*(q-1) := Int.mul_pos (Int.mul_pos ha ha) (by dsimp [q]; omega)
    rw [cmp] at lhs
    exact Int.pos_of_mul_pos_left lhs (Int.mul_pos (by dsimp [y]; omega) hf)
  have aeq : a=f+p*q := by dsimp [p,q]; grind only
  have fa : f < a := by
    have pos := Int.mul_pos ppos (show 0 < q by dsimp [q]; omega)
    omega
  have yf : y < f := by dsimp [y]; omega
  have product : y*f < a*a := Int.mul_lt_mul (Int.lt_trans yf fa) (Int.le_of_lt fa) hf (Int.le_of_lt ha)
  have small : p*(y*f) < p*(a*a) := Int.mul_lt_mul_of_pos_left product ppos
  have big : p*(a*a) ≤ a*a*(q-1) := by
    have bound := Int.mul_le_mul_of_nonneg_right (show p ≤ q-1 by dsimp [p,q]; omega)
      (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt ha))
    simpa [Int.mul_comm] using bound
  omega

private theorem second_and_fourth_neg_one (a c e f : Int) (ha : 0 < a) (he : 0 < e) (hf : 0 < f)
    (secondPos : 0 < f-2) (area : -a-(a+c)+(a+c+e)*f=0)
    (comparison : a*a*(f-2)=(a+c)*e*f) : False := by
  let p := a+c
  have cmp : a*a*(f-2)=p*(e*f) := by dsimp [p]; grind only
  have ppos : 0 < p := by
    have lhs := Int.mul_pos (Int.mul_pos ha ha) secondPos
    rw [cmp] at lhs
    exact Int.pos_of_mul_pos_left lhs (Int.mul_pos he hf)
  have aeq : a=p*(f-1)+e*f := by dsimp [p]; grind only
  have prod : p ≤ p*(f-1) := by
    have bound := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f-1 by omega) (Int.le_of_lt ppos)
    simpa using bound
  have pSmall : p < a := by have := Int.mul_pos he hf; omega
  have efSmall : e*f ≤ a := by
    have := Int.mul_nonneg (Int.le_of_lt ppos) (show 0 ≤ f-1 by omega)
    omega
  have left : p*(e*f) < a*a := Int.mul_lt_mul pSmall efSmall (Int.mul_pos he hf) (Int.le_of_lt ha)
  have right : a*a ≤ a*a*(f-2) := by
    have bound := Int.mul_le_mul_of_nonneg_left (show 1 ≤ f-2 by omega)
      (Int.mul_nonneg (Int.le_of_lt ha) (Int.le_of_lt ha))
    simpa using bound
  omega

/-- Signed-square patterns excluded by the area and derivative equations
when both generator totals are positive. -/
def ForwardSixExcludedPattern (a b c d e f : Int) : Prop :=
  (b=1 ∧ e = -1 ∧ f < 0) ∨
  (b = -1 ∧ e=1 ∧ a < 0 ∧ 0 < d ∧ f < 0) ∨
  (b=1 ∧ e=1 ∧ a ≠ 0 ∧ d*f < 0) ∨
  (b=1 ∧ e = -1 ∧ 0 < a ∧ 0 < f) ∨
  (c = -1 ∧ e = -1 ∧ 2 < a ∧ 0 < b ∧ 0 < f) ∨
  (b = -1 ∧ e=1 ∧ 0 < a ∧ d < 0 ∧ 0 < f) ∨
  (b = -1 ∧ d = -1 ∧ 0 < a ∧ 0 < e ∧ 0 < f)

/-- These seven patterns cannot satisfy the equations, with no bound on
the lengths of the other runs. -/
theorem forwardSix_excludedPattern_false (a b c d e f : Int)
    (firstPos : 0 < a+c+e) (secondPos : 0 < b+d+f)
    (difference : a+c+e-(b+d+f)=0 ∨ a+c+e-(b+d+f)=1)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (comparison : a*a*b*(b+d+f)=(a+c)*e*d*f)
    (core : forwardSixSecondCore a b c d (a+c+e) (a+c+e-(b+d+f))=0)
    (shape : ForwardSixExcludedPattern a b c d e f) : False := by
  have ordered : b+d+f ≤ a+c+e := by rcases difference <;> omega
  have gap : a+c+e ≤ (b+d+f)+1 := by rcases difference <;> omega
  have opposite := forwardSix_comparison_opposite a b c d e f area comparison
  rcases shape with ⟨rfl,rfl,hf⟩ | ⟨rfl,rfl,ha,hd,hf⟩ | ⟨rfl,rfl,ha,hd⟩ |
    ⟨rfl,rfl,ha,hf⟩ | ⟨rfl,rfl,ha,hb,hf⟩ | ⟨rfl,rfl,ha,hd,hf⟩ | ⟨rfl,rfl,ha,he,hf⟩
  · exact second_one_fifth_neg_one a c d f hf secondPos difference
      (by grind only) (by grind only) core
  · exact second_neg_one_fifth_one a c d f ha hd hf secondPos difference
      (by grind only) (by grind only) core
  · exact second_and_fifth_one a c d f ha hd firstPos secondPos (by simpa using comparison)
  · exact second_one_fifth_neg_one_last_pos a c d f ha secondPos ordered
      (by grind only) (by grind only)
  · have area' : a*b+(a-1)*d+(a-2)*f=0 := by grind only
    have cmp' : a*a*b*(b+d+f)=(a-1)*(-1)*d*f := by grind only
    have opposite' : -(f*f*(a-2))=a*b*(-1)*(d+f) := by grind only
    exact third_and_fifth_neg_one a b d f ha hb hf (by omega) area' cmp' opposite'
  · exact second_neg_one_fifth_one_last_pos a c d f ha hd hf secondPos gap
      (by grind only) (by grind only)
  · have area' : -a-(a+c)+(a+c+e)*f=0 := by grind only
    have cmp' : a*a*(f-2)=(a+c)*e*f := by grind only
    exact second_and_fourth_neg_one a c e f ha he hf (by omega) area' cmp'

/-- The arithmetic exclusions apply to normalized fifth powers whose
forward factor has positive totals in both generators. -/
theorem normalized_fifthPower_not_unitJones_of_six_run_pattern
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (firstPos : 0 < a.signedCopies+c.signedCopies+e.signedCopies)
    (secondPos : 0 < b.signedCopies+d.signedCopies+f.signedCopies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (shape : ForwardSixExcludedPattern a.signedCopies b.signedCopies c.signedCopies d.signedCopies e.signedCopies f.signedCopies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  obtain ⟨area,difference⟩ := squared_forward_six_run_moments v a b c d e f ha hb hc hd he hf factor unit
  have comparison := squared_forward_six_run_derivative_comparison v a b c d e f ha hb hc hd he hf factor unit
  have core := squared_forward_six_run_second_core_zero v a b c d e f ha hb hc hd he hf factor unit
  exact forwardSix_excludedPattern_false _ _ _ _ _ _ firstPos secondPos difference area comparison core shape

private theorem sign_square_of_nonzero (x : Int) (nonzero : x ≠ 0) : x.sign*x.sign = 1 := by
  rcases Int.lt_trichotomy x 0 with negative | zero | positive
  · simp [Int.sign_eq_neg_one_of_neg negative]
  · exact False.elim (nonzero zero)
  · simp [Int.sign_eq_one_of_pos positive]

/-- The derivative equations fix the signs of the two consecutive
partial totals when the full totals are positive. -/
theorem forwardSix_partial_total_signs (a b c d e f : Int)
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0) (en : e ≠ 0) (fn : f ≠ 0)
    (firstPos : 0 < a+c+e) (secondPos : 0 < b+d+f)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (comparison : a*a*b*(b+d+f)=(a+c)*e*d*f) :
    (a+c).sign = (b*d*e*f).sign ∧ (d+f).sign = (a*b*c*e).sign := by
  have opposite := forwardSix_comparison_opposite a b c d e f area comparison
  have left := congrArg Int.sign comparison
  have right := congrArg Int.sign opposite
  simp only [Int.sign_mul,sign_square_of_nonzero a an,Int.sign_eq_one_of_pos secondPos,
    Int.one_mul,Int.mul_one] at left
  simp only [Int.sign_mul,sign_square_of_nonzero f fn,Int.sign_eq_one_of_pos firstPos,
    Int.one_mul,Int.mul_one] at right
  have signA := sign_square_of_nonzero a an
  have signB := sign_square_of_nonzero b bn
  have signC := sign_square_of_nonzero c cn
  have signD := sign_square_of_nonzero d dn
  have signE := sign_square_of_nonzero e en
  have signF := sign_square_of_nonzero f fn
  constructor
  · simp only [Int.sign_mul]
    calc
      (a+c).sign = ((a+c).sign*e.sign*d.sign*f.sign)*d.sign*e.sign*f.sign := by grind only
      _ = _ := by rw [← left]
  · simp only [Int.sign_mul]
    calc
      (d+f).sign = (a.sign*b.sign*c.sign*(d+f).sign)*a.sign*b.sign*c.sign := by grind only
      _ = _ := by rw [← right]; grind only

/-- A signed exponent with its magnitude truncated at the given cap. -/
def capSquaredExponent (cap : Nat) (n : Int) : Int := max (-(cap:Int)) (min n (cap:Int))

@[simp] theorem capSquaredExponent_sign (cap : Nat) (positive : 0 < cap) (n : Int) :
    (capSquaredExponent cap n).sign = n.sign := by
  have signed : 0 < (cap:Int) := by omega
  rcases Int.lt_trichotomy n 0 with negative | zero | pos
  · rw [Int.sign_eq_neg_one_of_neg negative,Int.sign_eq_neg_one_of_neg]
    unfold capSquaredExponent
    omega
  · subst n
    have stays : capSquaredExponent cap 0 = 0 := by unfold capSquaredExponent; omega
    rw [stays]
  · rw [Int.sign_eq_one_of_pos pos,Int.sign_eq_one_of_pos]
    unfold capSquaredExponent
    omega

private theorem capSquaredExponent_scale (cap : Nat) (s n : Int) (hs : s=1 ∨ s= -1) :
    s*capSquaredExponent cap n = capSquaredExponent cap (s*n) := by
  rcases hs with rfl | rfl
  · simp
  · simp only [Int.neg_one_mul]
    unfold capSquaredExponent
    omega

/-- A sum of capped runs can come from a positive sum if it is already
positive or if a positive summand reached the cap. -/
def CappedSumPossible (cap : Nat) (xs : List Int) : Prop := (cap:Int) ∈ xs ∨ 0 < xs.sum

instance (cap : Nat) (xs : List Int) : Decidable (CappedSumPossible cap xs) := by
  unfold CappedSumPossible
  infer_instance

private theorem CappedSumPossible.of_positive (cap : Nat) (xs : List Int) (positive : 0 < xs.sum) :
    CappedSumPossible cap (xs.map (capSquaredExponent cap)) := by
  by_cases hit : (cap:Int) ∈ xs.map (capSquaredExponent cap)
  · exact .inl hit
  right
  have bounds : ∀ x ∈ xs, x ≤ capSquaredExponent cap x := by
    intro x mem
    by_cases le : x ≤ capSquaredExponent cap x
    · exact le
    · have clipped : capSquaredExponent cap x = cap := by unfold capSquaredExponent at *; omega
      exact False.elim (hit (List.mem_map.mpr ⟨x,mem,clipped⟩))
  have sumLe : xs.sum ≤ (xs.map (capSquaredExponent cap)).sum := by
    clear hit positive
    induction xs with
    | nil => exact Int.le_refl 0
    | cons x xs ih =>
      exact Int.add_le_add (bounds x (by simp)) (ih (fun t mem => bounds t (by simp [mem])))
  omega

/-- The area and partial-total signs provide a finite necessary test
on the capped exponents. -/
def ForwardSixCappedMomentTest (cap : Nat) (a b c d e f : Int) : Prop :=
  let p := (b*d*e*f).sign
  let q := (a*b*c*e).sign
  let x := (a*b).sign
  let y := p*d.sign
  let z := f.sign
  CappedSumPossible cap [a,c,e] ∧ CappedSumPossible cap [b,d,f] ∧
  CappedSumPossible cap [p*a,p*c] ∧ CappedSumPossible cap [q*d,q*f] ∧
  (p=1 ∨ 0<e) ∧ (q=1 ∨ 0<b) ∧
  (x=1 ∨ y=1 ∨ z=1) ∧ (x = -1 ∨ y = -1 ∨ z = -1)

instance (cap : Nat) (a b c d e f : Int) : Decidable (ForwardSixCappedMomentTest cap a b c d e f) := by
  unfold ForwardSixCappedMomentTest
  infer_instance

private theorem three_sum_signs (x y z : Int) (zn : z ≠ 0)
    (sum : x+y+z=0) :
    (x.sign=1 ∨ y.sign=1 ∨ z.sign=1) ∧ (x.sign = -1 ∨ y.sign = -1 ∨ z.sign = -1) := by
  simp only [Int.sign_eq_one_iff_pos,Int.sign_eq_neg_one_iff_neg]
  omega

private theorem signed_positive (n : Int) (hn : n ≠ 0) : 0 < n.sign*n := by
  rcases Int.lt_trichotomy n 0 with negative | zero | positive
  · simpa [Int.sign_eq_neg_one_of_neg negative] using Int.neg_pos_of_neg negative
  · exact False.elim (hn zero)
  · simpa [Int.sign_eq_one_of_pos positive] using positive

/-- The capped moment test is necessary for nonempty runs with both
full generator totals positive. -/
theorem forwardSix_cappedMomentTest (cap : Nat) (hcap : 0 < cap) (a b c d e f : Int)
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0) (en : e ≠ 0) (fn : f ≠ 0)
    (firstPos : 0 < a+c+e) (secondPos : 0 < b+d+f)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (comparison : a*a*b*(b+d+f)=(a+c)*e*d*f) :
    ForwardSixCappedMomentTest cap (capSquaredExponent cap a) (capSquaredExponent cap b)
      (capSquaredExponent cap c) (capSquaredExponent cap d) (capSquaredExponent cap e) (capSquaredExponent cap f) := by
  let clipped := capSquaredExponent cap
  let p := (b*d*e*f).sign
  let q := (a*b*c*e).sign
  obtain ⟨firstSign,secondSign⟩ := forwardSix_partial_total_signs a b c d e f an bn cn dn en fn
    firstPos secondPos area comparison
  change (a+c).sign = p at firstSign
  change (d+f).sign = q at secondSign
  have pNe : b*d*e*f ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero bn dn) en) fn
  have qNe : a*b*c*e ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero an bn) cn) en
  have pAlt : p=1 ∨ p = -1 := by
    rcases Int.sign_trichotomy (b*d*e*f) with pos | zero | neg
    · exact .inl pos
    · exact False.elim (pNe (Int.sign_eq_zero_iff_zero.mp zero))
    · exact .inr neg
  have qAlt : q=1 ∨ q = -1 := by
    rcases Int.sign_trichotomy (a*b*c*e) with pos | zero | neg
    · exact .inl pos
    · exact False.elim (qNe (Int.sign_eq_zero_iff_zero.mp zero))
    · exact .inr neg
  have pnonzero : a+c ≠ 0 := by
    intro zero
    rw [zero,Int.sign_zero] at firstSign
    exact pNe (Int.sign_eq_zero_iff_zero.mp firstSign.symm)
  have qnonzero : d+f ≠ 0 := by
    intro zero
    rw [zero,Int.sign_zero] at secondSign
    exact qNe (Int.sign_eq_zero_iff_zero.mp secondSign.symm)
  have psum : 0 < [p*a,p*c].sum := by
    simp only [List.sum_cons,List.sum_nil,Int.add_zero,← Int.mul_add]
    rw [← firstSign]
    exact signed_positive (a+c) pnonzero
  have qsum : 0 < [q*d,q*f].sum := by
    simp only [List.sum_cons,List.sum_nil,Int.add_zero,← Int.mul_add]
    rw [← secondSign]
    exact signed_positive (d+f) qnonzero
  have pfull : p=1 ∨ 0<clipped e := by
    rcases pAlt with pos | neg
    · exact .inl pos
    · right
      have before : a+c < 0 := Int.sign_eq_neg_one_iff_neg.mp (firstSign.trans neg)
      unfold clipped capSquaredExponent
      omega
  have qfull : q=1 ∨ 0<clipped b := by
    rcases qAlt with pos | neg
    · exact .inl pos
    · right
      have before : d+f < 0 := Int.sign_eq_neg_one_iff_neg.mp (secondSign.trans neg)
      unfold clipped capSquaredExponent
      omega
  have signs := three_sum_signs (a*b) ((a+c)*d) ((a+c+e)*f) (Int.mul_ne_zero (by omega) fn) area
  simp only [Int.sign_mul,firstSign,Int.sign_eq_one_of_pos firstPos,Int.one_mul] at signs
  unfold ForwardSixCappedMomentTest
  simp only [Int.sign_mul,capSquaredExponent_sign _ hcap]
  have pExpand : b.sign*d.sign*e.sign*f.sign = p := by simp [p]
  have qExpand : a.sign*b.sign*c.sign*e.sign = q := by simp [q]
  rw [pExpand,qExpand]
  change CappedSumPossible cap [clipped a,clipped c,clipped e] ∧
    CappedSumPossible cap [clipped b,clipped d,clipped f] ∧
    CappedSumPossible cap [p*clipped a,p*clipped c] ∧ CappedSumPossible cap [q*clipped d,q*clipped f] ∧
    (p=1 ∨ 0<clipped e) ∧ (q=1 ∨ 0<clipped b) ∧
    (a.sign*b.sign=1 ∨ p*d.sign=1 ∨ f.sign=1) ∧
    (a.sign*b.sign = -1 ∨ p*d.sign = -1 ∨ f.sign = -1)
  exact ⟨CappedSumPossible.of_positive cap [a,c,e] (by simpa [Int.add_assoc] using firstPos),
    CappedSumPossible.of_positive cap [b,d,f] (by simpa [Int.add_assoc] using secondPos),
    by simpa only [clipped,capSquaredExponent_scale _ _ _ pAlt,List.map_cons,List.map_nil] using CappedSumPossible.of_positive cap _ psum,
    by simpa only [clipped,capSquaredExponent_scale _ _ _ qAlt,List.map_cons,List.map_nil] using CappedSumPossible.of_positive cap _ qsum,
    pfull,qfull,signs.1,signs.2⟩

theorem KernelRun.capCopies_signedCopies (r : KernelRun) (cap : Nat) :
    (r.capCopies cap).signedCopies = capSquaredExponent cap r.signedCopies := by
  obtain ⟨side,sign,copies⟩ := r
  cases sign <;> simp [KernelRun.capCopies,KernelRun.signedCopies,Sign.exponent,capSquaredExponent] <;> omega

/-- The arithmetic test on capped exponents follows from unit Jones and
positive totals in both generators. -/
theorem squared_forward_six_unitJones_cappedMomentTest
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (firstPos : 0 < a.signedCopies+c.signedCopies+e.signedCopies)
    (secondPos : 0 < b.signedCopies+d.signedCopies+f.signedCopies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (cap : Nat) (hcap : 0 < cap) :
    ForwardSixCappedMomentTest cap (a.capCopies cap).signedCopies (b.capCopies cap).signedCopies
      (c.capCopies cap).signedCopies (d.capCopies cap).signedCopies (e.capCopies cap).signedCopies (f.capCopies cap).signedCopies := by
  obtain ⟨area,_⟩ := squared_forward_six_run_moments v a b c d e f ha hb hc hd he hf factor unit
  have comparison := squared_forward_six_run_derivative_comparison v a b c d e f ha hb hc hd he hf factor unit
  simp only [KernelRun.capCopies_signedCopies]
  exact forwardSix_cappedMomentTest cap hcap _ _ _ _ _ _
    (a.signedCopies_ne_zero (positive _ (by simp))) (b.signedCopies_ne_zero (positive _ (by simp)))
    (c.signedCopies_ne_zero (positive _ (by simp))) (d.signedCopies_ne_zero (positive _ (by simp)))
    (e.signedCopies_ne_zero (positive _ (by simp))) (f.signedCopies_ne_zero (positive _ (by simp)))
    firstPos secondPos area comparison

/-- At least one of the forward six runs must consist of one square
if the normalized fifth power has unit Jones. -/
theorem squared_forward_six_unitJones_one_short_run
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ r ∈ [a,b,c,d,e,f], r.copies=1 := by
  by_cases short : ∃ r ∈ [a,b,c,d,e,f], r.copies=1
  · exact short
  let double := fun r : KernelRun => {r with copies := 2*r.copies}
  let first := double a
  let rest := [b,c,d,e,f].map double
  have alt : Alternating first rest :=
    .next (by simp [first,double,ha,hb]) (.next (by simp [double,hb,hc]) (.next (by simp [double,hc,hd])
      (.next (by simp [double,hd,he]) (.next (by simp [double,he,hf]) .last))))
  have compatible : CompatibleEndpoints first (finalRun first rest) := by simp [CompatibleEndpoints,first,double,ha]
  have large : ∀ r ∈ first::rest, 3 ≤ r.copies := by
    intro r mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (show r ∈ [a,b,c,d,e,f].map double from mem)
    change 3 ≤ 2*s.copies
    have pos := positive s hs
    have ne : s.copies ≠ 1 := fun eq => short ⟨s,hs,eq⟩
    omega
  rw [squaredRunsSeed_eq_kernelRunsSeed] at factor
  exact False.elim (normalized_fifthPower_not_unitJones_of_three_plus_kernel_runs v first rest alt compatible large factor unit)

end Jones.TL₄.FoldKernelTransfer
