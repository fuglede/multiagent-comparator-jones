import Proofs.FourStrandSquaredSevenFiveLongFirstFourthDetection
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSameProfiles
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSameRows

/-! Reduction to two normalized prefix sums at the first-fourth representative. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

private def normalizeDifference (s z : Int) : Int := if s=1 then z else 1-z

/-- Normalize the area, second derivative, and signed exponents when
the two single squares have the same sign. -/
theorem fiveLongFirstFourthSame_normalized_data (s b c d e f g z : Int) (short : s=1 ∨ s= -1) (same : d=s)
    (difference : z=0 ∨ z=1) (opposite : b*c < 0) (terminal : 0 < b*g)
    (area : s*b+(s+c)*d+(s+c+e)*f=0)
    (balance : s+c+e+g-(b+d+f)=z)
    (core : forwardSevenSecondCore id s b c d (s+c+e) f z=0) :
    let E := s*(s+c+e)-2
    let B := s*b
    let C := s*c
    let F := s*f
    let Z := normalizeDifference s z
    (Z=0 ∨ Z=1) ∧ -1 ≤ s*z ∧ B=-(1+C+(E+2)*F) ∧ B*C < 0 ∧
      0 < B*(s*z+B+1+F-(E+2)) ∧
      (E+2)*F*(12*C*C+fiveLongFirstFourthSameLinear id E F Z*C+fiveLongFirstFourthSameConstant id E F Z)=0 ∧
      List.ofFn (fiveLongFirstFourthSameExponents s E F Z C)=[s,b,c,d,e,f,g] := by
  subst d
  let x := s+c+e
  let E := s*x-2
  let B := s*b
  let C := s*c
  let F := s*f
  let Z := normalizeDifference s z
  have square : s*s=1 := by rcases short with rfl | rfl <;> decide
  have scale (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have scalePair (p q : Int) : (s*p)*(s*q)=p*q := by
    calc
      _ = (s*s)*(p*q) := by ac_rfl
      _ = p*q := by rw [square,Int.one_mul]
  have xEq : E+2=s*x := by dsimp only [E]; omega
  have hEq : (E+2)*F=x*f := by rw [xEq]; exact scalePair x f
  have bValue : B=-(1+C+(E+2)*F) := by
    have cross : (s+c)*s = 1+s*c := by rw [Int.add_mul,square,Int.mul_comm c s]
    change B+(s+c)*s+x*f=0 at area
    rw [cross,← hEq] at area
    change B+(1+C)+(E+2)*F=0 at area
    omega
  have normCore : forwardSevenSecondCore id 1 B C 1 (E+2) F Z=0 := by
    rw [xEq]
    rcases short with rfl | rfl
    · simpa [B,C,x,F,Z,normalizeDifference] using core
    · have flipped := (forwardSevenSecondCore_negate (-1) b c (-1) x f z).trans core
      simpa [B,C,x,F,Z,normalizeDifference] using flipped
  have quadratic := fiveLongFirstFourthSameTransform C E F Z
  change forwardSevenSecondCore id 1 (-(1+C+(E+2)*F)) C 1 (E+2) F Z =
    (E+2)*F*(12*C*C+fiveLongFirstFourthSameLinear id E F Z*C+fiveLongFirstFourthSameConstant id E F Z) at quadratic
  rw [← bValue,normCore] at quadratic
  have zCases : Z=0 ∨ Z=1 := by
    rcases short with rfl | rfl <;> simp [Z,normalizeDifference] <;> omega
  have lowerDelta : -1 ≤ s*z := by
    rcases short with rfl | rfl <;> simp <;> omega
  have gNorm : s*g = s*z+B+1+F-(E+2) := by
    have gValue : g=z+b+s+f-x := by
      change x+g-(b+s+f)=z at balance
      omega
    rw [gValue,xEq]
    simp only [Int.mul_add,Int.mul_sub,square,B,F]
  have gExterior : (if s=1 then Z else 1-Z)+s*(B+1+F-(E+2))=g := by
    have zRecover : (if s=1 then Z else 1-Z)=z := by
      rcases short with rfl | rfl <;> simp [Z,normalizeDifference] <;> omega
    have rescale : s*(B+1+F-(E+2))=b+s+f-x := by
      rw [xEq]
      simp only [Int.mul_add,Int.mul_sub,Int.mul_one,B,F,scale]
    rw [zRecover,rescale]
    change x+g-(b+s+f)=z at balance
    omega
  have fifth : s*((E+2)-1-C)=e := by
    rw [xEq]
    simp only [Int.mul_sub,Int.mul_one,C,scale,x]
    omega
  refine ⟨zCases,lowerDelta,bValue,?_,?_,quadratic.symm,?_⟩
  · exact (scalePair b c).symm ▸ opposite
  · rw [← gNorm]
    exact (scalePair b g).symm ▸ terminal
  · change [s,s*(-(1+C+(E+2)*F)),s*C,s,s*((E+2)-1-C),s*F,
      (if s=1 then Z else 1-Z)+s*(-(1+C+(E+2)*F)+1+F-(E+2))] = [s,b,c,s,e,f,g]
    rw [← bValue,gExterior,fifth]
    simp only [B,C,F,scale]

private theorem cap_unit (n : Int) (short : n=1 ∨ n= -1) : capSquaredExponent 3 n=n := by
  rcases short with rfl | rfl <;> decide

private theorem signed_products (b c g : Int) (nonzeroB : b ≠ 0)
    (opposite : b.sign = -c.sign) (same : b.sign=g.sign) : b*c < 0 ∧ 0 < b*g := by
  by_cases bNegative : b < 0
  · have bSign := Int.sign_eq_neg_one_of_neg bNegative
    have cPositive := Int.pos_of_sign_eq_one (by omega : c.sign=1)
    have gNegative := Int.neg_of_sign_eq_neg_one (same.symm.trans bSign)
    exact ⟨Int.mul_neg_of_neg_of_pos bNegative cPositive,Int.mul_pos_of_neg_of_neg bNegative gNegative⟩
  · have bPositive : 0 < b := by omega
    have bSign := Int.sign_eq_one_of_pos bPositive
    have cNegative := Int.neg_of_sign_eq_neg_one (by omega : c.sign= -1)
    have gPositive := Int.pos_of_sign_eq_one (same.symm.trans bSign)
    exact ⟨Int.mul_neg_of_pos_of_neg bPositive cNegative,Int.mul_pos bPositive gPositive⟩

/-- The packed sign profile forces opposite second and third exponents
and equal signs for the second and terminal exponents. -/
theorem squared_first_seven_unitJones_fiveLong_first_fourth_products
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies)
    (same : d.signedCopies=a.signedCopies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    b.signedCopies*c.signedCopies<0 ∧ 0<b.signedCopies*g.signedCopies := by
  let s := a.signedCopies
  have shortA : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
  have shortD : d.signedCopies=1 ∨ d.signedCopies= -1 := d.signedCopies_of_single_square (bounds 3)
  have survived := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor 0 3 bounds unit
  have capSigns := List.all_eq_true.mp sevenFiveLongPairSurvivors_zero_three_same _ survived
  change ((capSquaredExponent 3 s != capSquaredExponent 3 d.signedCopies) ||
    ((capSquaredExponent 3 b.signedCopies).sign == (capSquaredExponent 3 g.signedCopies).sign &&
      (capSquaredExponent 3 b.signedCopies).sign == -(capSquaredExponent 3 c.signedCopies).sign)) = true at capSigns
  rw [cap_unit _ shortA,cap_unit _ shortD,same] at capSigns
  have signs : b.signedCopies.sign=g.signedCopies.sign ∧ b.signedCopies.sign= -c.signedCopies.sign := by
    simpa [s,capSquaredExponent_sign 3 (by decide : 0 < (3 : Nat))] using capSigns
  exact signed_products b.signedCopies c.signedCopies g.signedCopies
    (b.signedCopies_ne_zero (positive b (by simp))) signs.2 signs.1

/-- At the first-fourth representative, a unit-Jones candidate has
normalized prefix first-generator sum zero or two. -/
theorem squared_first_seven_unitJones_fiveLong_first_fourth_sum_zero_or_two
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    a.signedCopies*x=0 ∨ a.signedCopies*x=2 := by
  let s := a.signedCopies
  let x := s+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let E := s*x-2
  let B := s*b.signedCopies
  let C := s*c.signedCopies
  let F := s*f.signedCopies
  let Z := normalizeDifference s z
  let w := fiveLongFirstFourthSameExponents s E F Z C
  have shortA : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
  have same := squared_first_seven_unitJones_fiveLong_first_fourth_sameSign
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have ⟨opposite,terminal⟩ := squared_first_seven_unitJones_fiveLong_first_fourth_products
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds same unit
  have ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨normDiff,δBound,bValue,bOpp,gPos,factored,exponents⟩ := fiveLongFirstFourthSame_normalized_data s b.signedCopies c.signedCopies
    d.signedCopies e.signedCopies f.signedCopies g.signedCopies z shortA same difference opposite terminal area rfl core
  change s*x=0 ∨ s*x=2
  by_cases zero : s*x=0
  · exact Or.inl zero
  · have fLong := f.scaled_signedCopies_long s shortA (bounds 5)
    change F ≤ -3 ∨ 3 ≤ F at fLong
    have bLong := b.scaled_signedCopies_long s shortA (bounds 1)
    have factorNe : (E+2)*F ≠ 0 := Int.mul_ne_zero (by dsimp only [E]; omega) (by omega)
    have quadratic := (Int.mul_eq_zero.mp factored).resolve_left factorNe
    rcases fiveLongFirstFourthSame_finite_or_special E F Z C fLong normDiff quadratic with finite | special
    · have rejected := fiveLongFirstFourthSame_finite_rejected s E F Z C shortA normDiff finite quadratic
      have required := sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w exponents
        ha hb hc hd he hf hg positive factor unit
      have trace := (Bool.and_eq_true_iff.mp (sevenSquaredTraceTests_of_necessary required)).2
      change sevenSquaredTraceTest65537 w = true at trace
      rw [sevenSquaredTraceTest65537Table_eq] at rejected
      exact False.elim (Bool.noConfusion (trace.symm.trans rejected))
    · have cNonzero : C ≠ 0 := by
        intro cZero
        change B*C < 0 at bOpp
        simp [cZero] at bOpp
      have rows := fiveLongFirstFourthSame_special_rows E F Z C B (s*z)
        normDiff special bValue bLong cNonzero bOpp δBound gPos quadratic
      dsimp only [E] at rows
      omega

end Jones.TL₄.FoldKernelTransfer
