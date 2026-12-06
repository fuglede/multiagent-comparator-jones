import Proofs.EKTClaspRatioBounds

/-!
# Dyadic interval test for two twist blocks

At bracket parameter two, divide each pair of twist weights by its
dominant signed power of two. Each remaining variable is then either
one or in the interval from minus one sixteenth to one sixteenth.
The exact discrete ratios allow those intervals to be subdivided
while still covering arbitrary signs and block lengths.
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

def TwistDirection.ratioRange : TwistDirection → TwistRatioRange
  | .positive | .negative => .tail 1
  | .zero => .point 1

def TwistDirection.ratioInterval (d : TwistDirection) : Interval := d.ratioRange.interval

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

private theorem twist_factor (ss : List Sign) :
    ∃ (d : TwistDirection) (n : Int) (s r : Rat),
      (s = 1 ∨ s = -1) ∧ d.ratioRange.Contains r ∧
      throughTwistWeight 2 ss = (s*(2 : Rat)^n)*d.throughRatio r ∧
      turnbackTwistWeight 2 ss = (s*(2 : Rat)^n)*d.turnbackRatio r := by
  let w := twistWrithe ss
  let s := (-1 : Rat)^ss.length
  have parity := twistWrithe_parity ss
  change w%2 = _ at parity
  have parityAbs : ss.length%2 = w.natAbs%2 := by
    by_cases nonneg : 0 ≤ w
    · have value := Int.natAbs_of_nonneg nonneg
      omega
    · have value := Int.ofNat_natAbs_of_nonpos (show w ≤ 0 by omega)
      omega
  have signAbs : s = (-1 : Rat)^w.natAbs := by
    change (-1 : Rat)^ss.length = (-1 : Rat)^w.natAbs
    rw [negOne_pow, negOne_pow, parityAbs]
  have paritySign : s = 1 ∨ s = -1 := by
    change (-1 : Rat)^ss.length = 1 ∨ (-1 : Rat)^ss.length = -1
    rw [negOne_pow]
    split <;> simp
  have square : s*s = 1 := by rcases paritySign with h | h <;> rw [h] <;> decide +kernel
  obtain ⟨p,q⟩ := twistWeights_two ss
  change throughTwistWeight 2 ss = (2 : Rat)^w at p
  change turnbackTwistWeight 2 ss = s*(2 : Rat)^(-3*w) at q
  by_cases zero : w = 0
  · have even : ss.length%2 = 0 := by omega
    have sign : s = 1 := by simp [s, negOne_pow, even]
    refine ⟨.zero,0,1,1,.inl rfl,rfl,?_,?_⟩
    · rw [p, zero]
      decide +kernel
    · rw [q, sign, zero]
      decide +kernel
  · by_cases positive : 0 < w
    · have magnitude := Int.natAbs_of_nonneg (show 0 ≤ w by omega)
      have member : TwistDirection.positive.ratioRange.Contains (s*(2 : Rat)^(-4*w)) := by
        refine ⟨w.natAbs,by omega,?_⟩
        rw [twistRatio, ← signAbs, magnitude]
      refine ⟨.positive,w,1,s*(2 : Rat)^(-4*w),.inl rfl,member,?_,?_⟩
      · change throughTwistWeight 2 ss = 1*(2 : Rat)^w*1
        rw [p, Rat.one_mul, Rat.mul_one]
      · have exponent : (2 : Rat)^(-3*w) = (2 : Rat)^w*(2 : Rat)^(-4*w) := by
          rw [← Rat.zpow_add (by decide : (2 : Rat) ≠ 0)]
          congr 1
          omega
        change turnbackTwistWeight 2 ss = 1*(2 : Rat)^w*(s*(2 : Rat)^(-4*w))
        rw [q, exponent]
        grind
    · have magnitude := Int.ofNat_natAbs_of_nonpos (show w ≤ 0 by omega)
      have member : TwistDirection.negative.ratioRange.Contains (s*(2 : Rat)^(4*w)) := by
        refine ⟨w.natAbs,by omega,?_⟩
        rw [twistRatio, ← signAbs, magnitude, show (-4 : Int)*(-w) = 4*w by omega]
      refine ⟨.negative,-3*w,s,s*(2 : Rat)^(4*w),paritySign,member,?_,?_⟩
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

/-- No two twist blocks make this profile a signed integral power of two. -/
def ProfileExcludesUnit (p : Coefficients) : Prop :=
  ∀ (left right : List Sign) (n : Int) (s : Rat), s = 1 ∨ s = -1 →
    s*(2 : Rat)^n*weightedProfile p (throughTwistWeight 2 left) (turnbackTwistWeight 2 left)
      (throughTwistWeight 2 right) (turnbackTwistWeight 2 right) ≠ 1

private theorem profile_excludesUnit_of_bounds (profile : Coefficients)
    (bound : ∀ (l r : TwistDirection) (a b : Rat), l.ratioRange.Contains a → r.ratioRange.Contains b →
      ∃ k : Int, (2 : Rat)^k < (orientTwistProfile profile l r).value a b ∧
          (orientTwistProfile profile l r).value a b < (2 : Rat)^(k+1) ∨
        (2 : Rat)^k < -(orientTwistProfile profile l r).value a b ∧
          -(orientTwistProfile profile l r).value a b < (2 : Rat)^(k+1)) :
    ProfileExcludesUnit profile := by
  intro left right n s sign
  obtain ⟨l,u,g,a,hg,ha,lu,lv⟩ := twist_factor left
  obtain ⟨r,v,h,b,hh,hb,ru,rv⟩ := twist_factor right
  let p := orientTwistProfile profile l r
  obtain ⟨k,inside⟩ := bound l r a b ha hb
  have combined : s*g*h = 1 ∨ s*g*h = -1 := by
    rcases sign with hs | hs <;> rcases hg with h₁ | h₁ <;> rcases hh with h₂ | h₂ <;>
      rw [hs,h₁,h₂] <;> decide +kernel
  rw [lu, lv, ru, rv, weightedProfile_factor]
  change s*(2 : Rat)^n*(g*(2 : Rat)^u*(h*(2 : Rat)^v)*p.value a b) ≠ 1
  have scaled := octave_not_unit_scaled (p.value a b) k (n+u+v) (s*g*h) combined inside
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0), Rat.zpow_add (by decide : (2 : Rat) ≠ 0)] at scaled
  grind

private def orientDiagonal (p : Coefficients) (d : TwistDirection) : Coefficients :=
  orientTwistProfile ⟨p.constant,p.mixed,0,0⟩ d .zero

private theorem rat_prod_append (xs ys : List Rat) : (xs ++ ys).prod = xs.prod * ys.prod := by
  induction xs with
  | nil => simp only [List.nil_append, List.prod_nil, Rat.one_mul]
  | cons x xs ih => simp only [List.cons_append, List.prod_cons, ih, Rat.mul_assoc]

private theorem diagonal_factor (p : Coefficients) (offDiagonal : p.left = 0 ∧ p.right = 0)
    (left right : List Sign) (d : TwistDirection) (scale r : Rat)
    (through : throughTwistWeight 2 (left ++ right) = scale*d.throughRatio r)
    (turnback : turnbackTwistWeight 2 (left ++ right) = scale*d.turnbackRatio r) :
    weightedProfile p (throughTwistWeight 2 left) (turnbackTwistWeight 2 left)
      (throughTwistWeight 2 right) (turnbackTwistWeight 2 right) = scale*(orientDiagonal p d).value r 0 := by
  have straightProduct : throughTwistWeight 2 left * throughTwistWeight 2 right = throughTwistWeight 2 (left++right) := by
    simp only [throughTwistWeight, List.map_append, rat_prod_append]
  have turnbackProduct : turnbackTwistWeight 2 left * turnbackTwistWeight 2 right = turnbackTwistWeight 2 (left++right) := by
    simp only [turnbackTwistWeight, List.map_append, rat_prod_append]
  calc
    _ = p.constant*(throughTwistWeight 2 left * throughTwistWeight 2 right) +
        p.mixed*(turnbackTwistWeight 2 left * turnbackTwistWeight 2 right) := by
      simp only [weightedProfile, offDiagonal.1, offDiagonal.2]
      grind
    _ = _ := by
      rw [straightProduct, turnbackProduct, through, turnback]
      cases d <;> simp only [orientDiagonal, orientTwistProfile, orientProfileLeft, orientProfileRight,
        TwistDirection.throughRatio, TwistDirection.turnbackRatio, Coefficients.value] <;> grind

private theorem diagonal_excludesUnit (p : Coefficients) (offDiagonal : p.left = 0 ∧ p.right = 0)
    (fuel : Nat) (checked : ∀ d : TwistDirection,
      TwistRatioRange.check (orientDiagonal p d) fuel d.ratioRange (.point 0) = true) :
    ProfileExcludesUnit p := by
  intro left right n s sign
  obtain ⟨d,k,g,x,hg,hx,through,turnback⟩ := twist_factor (left++right)
  obtain ⟨e,inside⟩ := TwistRatioRange.check_sound (orientDiagonal p d) fuel d.ratioRange (.point 0)
    x 0 hx rfl (checked d)
  have combined : s*g = 1 ∨ s*g = -1 := by
    rcases sign with hs | hs <;> rcases hg with h | h <;> rw [hs,h] <;> decide +kernel
  rw [diagonal_factor p offDiagonal left right d _ x through turnback]
  have scaled := octave_not_unit_scaled (orientDiagonal p d |>.value x 0) e (n+k) (s*g) combined inside
  rw [Rat.zpow_add (by decide : (2 : Rat) ≠ 0)] at scaled
  grind

private def directions : List TwistDirection := [.positive,.negative,.zero]

private theorem mem_directions (d : TwistDirection) : d ∈ directions := by cases d <;> simp [directions]

/-- Certify all signs and twist exponents for a two-gap profile. A
diagonal profile depends only on the concatenated twist block. -/
def checkTwistProfile (p : Coefficients) (fuel : Nat) : Bool :=
  if p.left = 0 ∧ p.right = 0 then
    directions.all fun d => TwistRatioRange.check (orientDiagonal p d) fuel d.ratioRange (.point 0)
  else
    directions.all fun l => directions.all fun r =>
      TwistRatioRange.check (orientTwistProfile p l r) fuel l.ratioRange r.ratioRange

theorem checkTwistProfile_sound (p : Coefficients) (fuel : Nat) (checked : checkTwistProfile p fuel = true) :
    ProfileExcludesUnit p := by
  unfold checkTwistProfile at checked
  split at checked
  · rename_i diagonal
    exact diagonal_excludesUnit p diagonal fuel (fun d => List.all_eq_true.mp checked d (mem_directions d))
  · apply profile_excludesUnit_of_bounds
    intro l r a b ha hb
    exact TwistRatioRange.check_sound (orientTwistProfile p l r) fuel l.ratioRange r.ratioRange a b ha hb
      (List.all_eq_true.mp (List.all_eq_true.mp checked l (mem_directions l)) r (mem_directions r))

/-- If the rectangles for the two gaps pass the dyadic test, no signed
power of two times the clasp evaluation can give one. -/
theorem clasp_twoTwists_excluded_at_two (front : BraidWord 3) (i : Fin 3) (left : List Sign)
    (middle : BraidWord 3) (j : Fin 3) (right : List Sign) (tail : BraidWord 3) (x y : BracketVector)
    (checked : ∀ l r : TwistDirection,
      checkRectangle (orientTwistProfile (claspTwistProfile front i middle j tail x y) l r)
        l.ratioInterval r.ratioInterval = true) (n : Int) (s : Rat) (sign : s = 1 ∨ s = -1) :
    s*(2 : Rat)^n*claspEvaluation 2 (front ++ (twistBlock i left ++ (middle ++ (twistBlock j right ++ tail)))) x y ≠ 1 := by
  rw [claspTwistProfile_correct]
  exact profile_excludesUnit_of_bounds _ (fun l r a b ha hb =>
    checkRectangle_sound _ _ _ a b (TwistRatioRange.inside ha) (TwistRatioRange.inside hb) (checked l r))
      left right n s sign

theorem clasp_twoTwists_nonunit_of_profile (front : BraidWord 3) (i : Fin 3) (left : List Sign)
    (middle : BraidWord 3) (j : Fin 3) (right : List Sign) (tail : BraidWord 3) (x y : BracketVector)
    (excluded : ProfileExcludesUnit (claspTwistProfile front i middle j tail x y)) (writhe : Int) :
    coefficient (addShift [] (claspBracketFor
      (front ++ (twistBlock i left ++ (middle ++ (twistBlock j right ++ tail)))) x y)
      (-3*writhe) (Khovanov.paritySign writhe)) ≠ oneCoefficient := by
  intro unit
  have ha : (2 : Rat) ≠ 0 := by decide
  have h := evaluate_congr 2 (q := [(0,1)]) (fun e => by rw [congrFun unit e]; simp [coefficient, oneCoefficient])
  rw [evaluate_addShift _ ha, ← claspEvaluation_correct _ ha, claspTwistProfile_correct] at h
  simp only [show evaluate 2 [] = 0 from rfl, Rat.zero_add,
    show evaluate 2 [(0,1)] = 1 by decide +kernel, Rat.mul_assoc] at h
  have sign : (Khovanov.paritySign writhe : Rat) = 1 ∨ (Khovanov.paritySign writhe : Rat) = -1 := by
    unfold Khovanov.paritySign
    split <;> simp
  exact excluded left right (-3*writhe) (Khovanov.paritySign writhe) sign (by simpa only [Rat.mul_assoc] using h)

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
  apply clasp_twoTwists_nonunit_of_profile [] 1 left (claspWord.take 5) 2 right (claspWord.drop 5)
    tangleFiveOneTwo (mirrorBracket tangleFiveOneTwo) _ writhe
  rw [sample_clasp_profile]
  exact profile_excludesUnit_of_bounds _ (fun l r a b ha hb =>
    checkRectangle_sound _ _ _ a b (TwistRatioRange.inside ha) (TwistRatioRange.inside hb) (sample_rectangles l r))

end Jones.EKT
