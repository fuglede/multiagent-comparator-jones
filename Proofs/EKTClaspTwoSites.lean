import Proofs.EKTClaspTwistReconnection
import Proofs.RationalBilinearBounds

/-!
# Dyadic interval test for two twist blocks

At bracket parameter two, divide each pair of twist weights by its
dominant signed power of two. Each remaining variable is then either
one or in the interval from minus one sixteenth to one sixteenth.
Checking a rectangle for each choice of dominant channels gives an
obstruction valid for arbitrary crossing signs and block lengths.
-/

namespace Jones.EKT

open Lean.Grind RationalBilinear SparseLaurent

private def weightedProfile (p : Coefficients) (v w x y : Rat) : Rat :=
  p.constant*v*x + p.left*w*x + p.right*v*y + p.mixed*w*y

/-- The four channel coefficients for the two fixed gaps at bracket parameter two. -/
def claspTwistProfile (front : BraidWord 3) (i : Fin 3) (middle : BraidWord 3) (j : Fin 3)
    (tail : BraidWord 3) (x y : BracketVector) : Coefficients :=
  let base := claspEvaluation 2 (front ++ (middle ++ tail)) x y
  let left := (-4/17 : Rat)*claspCapEvaluation 2 front i (middle ++ tail) x y
  let right := (-4/17 : Rat)*claspCapEvaluation 2 (front ++ middle) j tail x y
  let both := (16/289 : Rat)*claspDoubleCapEvaluation 2 front i middle j tail x y
  ⟨base-left-right+both,left-both,right-both,both⟩

private theorem claspTwistProfile_correct (front : BraidWord 3) (i : Fin 3) (left : List Sign)
    (middle : BraidWord 3) (j : Fin 3) (right : List Sign) (tail : BraidWord 3) (x y : BracketVector) :
    claspEvaluation 2 (front ++ (twistBlock i left ++ (middle ++ (twistBlock j right ++ tail)))) x y =
      weightedProfile (claspTwistProfile front i middle j tail x y)
        (throughTwistWeight 2 left) (turnbackTwistWeight 2 left)
        (throughTwistWeight 2 right) (turnbackTwistWeight 2 right) := by
  have cap (ss : List Sign) : twistCapWeight 2 ss =
      (-4/17 : Rat)*(turnbackTwistWeight 2 ss-throughTwistWeight 2 ss) := by
    rw [twistCapWeight, Rat.div_def, show (TwoPassTrace.loopValue 2)⁻¹ = (-4/17 : Rat) by decide +kernel,
      Rat.mul_comm]
  rw [claspEvaluation_twoTwists 2 (by decide +kernel), cap left, cap right]
  simp only [weightedProfile, claspTwistProfile]
  grind

inductive TwistDirection where
  | positive
  | negative
  | zero
  deriving DecidableEq

def TwistDirection.ratioInterval : TwistDirection → Interval
  | .positive | .negative => ⟨-1/16,1/16⟩
  | .zero => ⟨1,1⟩

private def TwistDirection.throughRatio : TwistDirection → Rat → Rat
  | .negative, r => r
  | _, _ => 1

private def TwistDirection.turnbackRatio : TwistDirection → Rat → Rat
  | .negative, _ => 1
  | _, r => r

private def orientProfileLeft (p : Coefficients) : TwistDirection → Coefficients
  | .negative => ⟨p.left,p.constant,p.mixed,p.right⟩
  | _ => p

private def orientProfileRight (p : Coefficients) : TwistDirection → Coefficients
  | .negative => ⟨p.right,p.mixed,p.constant,p.left⟩
  | _ => p

/-- Reorder the coefficients so the constant term uses the dominant channels. -/
def orientTwistProfile (p : Coefficients) (l r : TwistDirection) : Coefficients :=
  orientProfileRight (orientProfileLeft p l) r

private theorem weightedProfile_factor (p : Coefficients) (l r : TwistDirection) (v w x y : Rat) :
    weightedProfile p (v*l.throughRatio x) (v*l.turnbackRatio x) (w*r.throughRatio y) (w*r.turnbackRatio y) =
      v*w*(orientTwistProfile p l r).value x y := by
  cases l <;> cases r <;>
    simp only [weightedProfile, orientTwistProfile, orientProfileLeft, orientProfileRight,
      TwistDirection.throughRatio, TwistDirection.turnbackRatio, Coefficients.value] <;> grind

private theorem ratio_bound (s : Rat) (sign : s = 1 ∨ s = -1) (e : Int) (small : e ≤ -4) :
    (-1/16 : Rat) ≤ s*(2 : Rat)^e ∧ s*(2 : Rat)^e ≤ (1/16 : Rat) := by
  have upper := two_zpow_mono small
  rw [show (2 : Rat)^(-4 : Int) = (1/16 : Rat) by decide +kernel] at upper
  have pos : 0 < (2 : Rat)^e := Rat.zpow_pos (by decide)
  rcases sign with hs | hs <;> rw [hs] <;> grind

private theorem twist_factor (ss : List Sign) :
    ∃ (d : TwistDirection) (n : Int) (s r : Rat),
      (s = 1 ∨ s = -1) ∧ (d.ratioInterval.lower ≤ r ∧ r ≤ d.ratioInterval.upper) ∧
      throughTwistWeight 2 ss = (s*(2 : Rat)^n)*d.throughRatio r ∧
      turnbackTwistWeight 2 ss = (s*(2 : Rat)^n)*d.turnbackRatio r := by
  let w := twistWrithe ss
  let s := (-1 : Rat)^ss.length
  have paritySign : s = 1 ∨ s = -1 := by
    change (-1 : Rat)^ss.length = 1 ∨ (-1 : Rat)^ss.length = -1
    rw [negOne_pow]
    split <;> simp
  have square : s*s = 1 := by rcases paritySign with h | h <;> rw [h] <;> decide +kernel
  obtain ⟨p,q⟩ := twistWeights_two ss
  change throughTwistWeight 2 ss = (2 : Rat)^w at p
  change turnbackTwistWeight 2 ss = s*(2 : Rat)^(-3*w) at q
  by_cases zero : w = 0
  · have parity := twistWrithe_parity ss
    change w%2 = _ at parity
    have even : ss.length%2 = 0 := by omega
    have sign : s = 1 := by simp [s, negOne_pow, even]
    refine ⟨.zero,0,1,1,.inl rfl,by decide +kernel,?_,?_⟩
    · rw [p, zero]
      decide +kernel
    · rw [q, sign, zero]
      decide +kernel
  · by_cases positive : 0 < w
    · refine ⟨.positive,w,1,s*(2 : Rat)^(-4*w),.inl rfl,ratio_bound s paritySign _ (by omega),?_,?_⟩
      · change throughTwistWeight 2 ss = 1*(2 : Rat)^w*1
        rw [p, Rat.one_mul, Rat.mul_one]
      · have exponent : (2 : Rat)^(-3*w) = (2 : Rat)^w*(2 : Rat)^(-4*w) := by
          rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
          congr 1
          omega
        change turnbackTwistWeight 2 ss = 1*(2 : Rat)^w*(s*(2 : Rat)^(-4*w))
        rw [q, exponent]
        grind
    · refine ⟨.negative,-3*w,s,s*(2 : Rat)^(4*w),paritySign,ratio_bound s paritySign _ (by omega),?_,?_⟩
      · have exponent : (2 : Rat)^w = (2 : Rat)^(-3*w)*(2 : Rat)^(4*w) := by
          rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
          congr 1
          omega
        rw [p, exponent, TwistDirection.throughRatio]
        grind
      · rw [q, TwistDirection.turnbackRatio, Rat.mul_one]

private theorem octave_not_power {value : Rat} {k : Int} (lo : (2 : Rat)^k < value)
    (hi : value < (2 : Rat)^(k+1)) (n : Int) : value ≠ (2 : Rat)^n := by
  intro eq
  rw [eq] at lo hi
  by_cases le : n ≤ k
  · exact (Rat.not_le.mpr lo) (two_zpow_mono le)
  · exact (Rat.not_le.mpr hi) (two_zpow_mono (by omega))

private theorem octave_not_unit_scaled (v : Rat) (k n : Int) (s : Rat) (sign : s = 1 ∨ s = -1)
    (between : (2 : Rat)^k < v ∧ v < (2 : Rat)^(k+1) ∨ (2 : Rat)^k < -v ∧ -v < (2 : Rat)^(k+1)) :
    s*(2 : Rat)^n*v ≠ 1 := by
  intro unit
  have cancel : (2 : Rat)^n*(2 : Rat)^(-n) = 1 := by
    rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0), show n + -n = 0 by omega, Rat.zpow_zero]
  have signed : s*v = (2 : Rat)^(-n) := by
    calc
      s*v = (s*(2 : Rat)^n*v)*(2 : Rat)^(-n) := by grind
      _ = _ := by rw [unit, Rat.one_mul]
  have positive : (0 : Rat) < (2 : Rat)^(-n) := Rat.zpow_pos (by decide)
  have basePos : (0 : Rat) < (2 : Rat)^k := Rat.zpow_pos (by decide)
  rcases sign with h | h <;> rcases between with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> rw [h] at signed
  · exact octave_not_power lo hi (-n) (by grind)
  · grind
  · grind
  · exact octave_not_power lo hi (-n) (by grind)

/-- If the rectangles for the two gaps pass the dyadic test, no signed
power of two times the clasp evaluation can give one. -/
theorem clasp_twoTwists_excluded_at_two (front : BraidWord 3) (i : Fin 3) (left : List Sign)
    (middle : BraidWord 3) (j : Fin 3) (right : List Sign) (tail : BraidWord 3) (x y : BracketVector)
    (checked : ∀ l r : TwistDirection,
      checkRectangle (orientTwistProfile (claspTwistProfile front i middle j tail x y) l r)
        l.ratioInterval r.ratioInterval = true) (n : Int) (s : Rat) (sign : s = 1 ∨ s = -1) :
    s*(2 : Rat)^n*claspEvaluation 2 (front ++ (twistBlock i left ++ (middle ++ (twistBlock j right ++ tail)))) x y ≠ 1 := by
  obtain ⟨l,u,g,a,hg,ha,lu,lv⟩ := twist_factor left
  obtain ⟨r,v,h,b,hh,hb,ru,rv⟩ := twist_factor right
  let p := orientTwistProfile (claspTwistProfile front i middle j tail x y) l r
  obtain ⟨k,inside⟩ := checkRectangle_sound p l.ratioInterval r.ratioInterval a b ha hb (checked l r)
  have combined : s*g*h = 1 ∨ s*g*h = -1 := by
    rcases sign with hs | hs <;> rcases hg with h₁ | h₁ <;> rcases hh with h₂ | h₂ <;>
      rw [hs,h₁,h₂] <;> decide +kernel
  rw [claspTwistProfile_correct, lu, lv, ru, rv, weightedProfile_factor]
  change s*(2 : Rat)^n*(g*(2 : Rat)^u*(h*(2 : Rat)^v)*p.value a b) ≠ 1
  have scaled := octave_not_unit_scaled (p.value a b) k (n+u+v) (s*g*h) combined inside
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_add (by decide : (2 : Rat) ≠ 0)] at scaled
  grind

private def sampleProfile : Coefficients :=
  ⟨(16/289 : Rat)*(193916956981486352926767/4398046511104),
    (16/289 : Rat)*(-126725374237143979476543/4398046511104),
    (16/289 : Rat)*(-126725374237143979476543/4398046511104),
    (16/289 : Rat)*(59533791155182816822351/4398046511104)⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem sample_clasp_profile :
    claspTwistProfile [] 1 (claspWord.take 5) 2 (claspWord.drop 5) tangleFiveOneTwo
      (mirrorBracket tangleFiveOneTwo) = sampleProfile := by
  decide +kernel

private theorem sample_rectangles (l r : TwistDirection) :
    checkRectangle (orientTwistProfile sampleProfile l r) l.ratioInterval r.ratioInterval = true := by
  cases l <;> cases r <;> decide +kernel

/-- The two positive singleton blocks pass the unnormalized test at one. -/
theorem clasp_twists_cuts_zero_five_positive_at_one :
    claspEvaluation 1 (twistBlock 1 [.positive] ++ (claspWord.take 5 ++
      (twistBlock 2 [.positive] ++ claspWord.drop 5))) tangleFiveOneTwo
      (mirrorBracket tangleFiveOneTwo) = 1 := by
  decide +kernel

/-- The EKT clasp with blocks at cut zero, gap one and cut five, gap two
has nonunit Jones under every writhe normalization. Each block can use
any sequence of signs. The cut and gap numbers start at zero. -/
theorem clasp_twists_cuts_zero_five_nonunit (left right : List Sign) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor
      (twistBlock 1 left ++ (claspWord.take 5 ++ (twistBlock 2 right ++ claspWord.drop 5)))
      tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)) (-3*writhe) (Khovanov.paritySign writhe)) ≠
      oneCoefficient := by
  intro unit
  have ha : (2 : Rat) ≠ 0 := by decide
  have h := evaluate_congr 2 (q := [(0,1)]) (fun e => by rw [congrFun unit e]; simp [coefficient, oneCoefficient])
  rw [evaluate_addShift _ ha, ← claspEvaluation_correct _ ha] at h
  simp only [show evaluate 2 [] = 0 from rfl, Rat.zero_add,
    show evaluate 2 [(0,1)] = 1 by decide +kernel, Rat.mul_assoc] at h
  have sign : (Khovanov.paritySign writhe : Rat) = 1 ∨ (Khovanov.paritySign writhe : Rat) = -1 := by
    unfold Khovanov.paritySign
    split <;> simp
  exact clasp_twoTwists_excluded_at_two [] 1 left (claspWord.take 5) 2 right (claspWord.drop 5)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo)
    (fun l r => by rw [sample_clasp_profile]; exact sample_rectangles l r)
    (-3*writhe) (Khovanov.paritySign writhe) sign (by simpa only [Rat.mul_assoc, List.nil_append] using h)

end Jones.EKT
