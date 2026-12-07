import Proofs.FourStrandSquaredRunDerivatives
import Proofs.FourStrandFoldKernelTraceDuality
import Proofs.FourStrandSquaredRunLeadingTrace

/-!
# The fourth Burau derivative for six squared runs

Comparing the fourth derivative at one with the second derivative at
minus one gives a further constraint on six forward squared runs.
-/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind SparseLaurent LaurentCornerMatrix
open MatrixTraceDerivatives (FirstJet SecondJet jetValue_add jetSlope_add jetSlope_mul)
attribute [local instance] Lean.Grind.Ring.intCast

private theorem jet_ext {a b : FirstJet K} (value : a.value = b.value) (slope : a.slope = b.slope) : a = b := by
  cases a; cases b; congr

private theorem jetValue_mul [CommRing K] (a b : FirstJet K) : (a*b).value = a.value*b.value := rfl
@[local simp] private theorem value_zero [CommRing K] : (0 : FirstJet K).value = 0 := rfl
@[local simp] private theorem slope_zero [CommRing K] : (0 : FirstJet K).slope = 0 := rfl
@[local simp] private theorem value_one [CommRing K] : (1 : FirstJet K).value = 1 := rfl
@[local simp] private theorem slope_one [CommRing K] : (1 : FirstJet K).slope = 0 := rfl

private abbrev ThirdJet := FirstJet SecondJet
private abbrev FourthJet := FirstJet ThirdJet

private def packThird (v x y z : Int) : ThirdJet := ⟨⟨⟨v,x⟩,⟨x,y⟩⟩,⟨⟨x,y⟩,⟨y,z⟩⟩⟩

private def pack (v x y z w : Int) : FourthJet := ⟨packThird v x y z,packThird x y z w⟩

private def monomial (e : Int) : FourthJet :=
  pack 1 e (e*(e-1)) (e*(e-1)*(e-2)) (e*(e-1)*(e-2)*(e-3))

private def fourth (jet : FourthJet) : Int := jet.slope.slope.slope.slope

private theorem monomial_add (a b : Int) : monomial (a+b) = monomial a*monomial b := by
  apply jet_ext <;> apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [monomial,pack,packThird,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul] <;> grind only

local notation "jetMatrix" => burauMatrix (monomial 1) (monomial (-1))

private def row (a b c : FourthJet) (j : Fin 3) : FourthJet := if j = 0 then a else if j = 1 then b else c
private def rows (a b c : Fin 3 → FourthJet) (i j : Fin 3) : FourthJet := if i = 0 then a j else if i = 1 then b j else c j

private def xPowerData (n : Int) : Matrix FourthJet :=
  rows
    (row (pack 1 (-2*n) (4*n*n+2*n) (-(2*n)*(2*n+1)*(2*n+2)) ((2*n)*(2*n+1)*(2*n+2)*(2*n+3)))
      (pack 0 n (-2*n*(n+1)) (n*(n+1)*(4*n+5)) (-8*n*(n+1)*(n+1)*(n+2))) 0)
    (row 0 1 0)
    (row 0 (pack 0 (-n) (-2*n*n) (-n*(n-1)*(4*n+1)) (-4*n*(n-1)*(2*n*n-2*n-1)))
      (pack 1 (2*n) (4*n*n-2*n) ((2*n)*(2*n-1)*(2*n-2)) ((2*n)*(2*n-1)*(2*n-2)*(2*n-3))))

private def genB : Matrix FourthJet := rows (row 1 0 0) (row (pack 1 1 0 0 0) (pack (-1) (-1) 0 0 0) 1) (row 0 0 1)
private def genBInv : Matrix FourthJet :=
  rows (row 1 0 0) (row 1 (pack (-1) 1 (-2) 6 (-24)) (pack 1 (-1) 2 (-6) 24)) (row 0 0 1)
private def referenceData : Matrix FourthJet :=
  rows (row (pack (-1) (-2) (-2) 0 0) (pack 1 1 0 0 0) (pack 0 1 2 0 0))
    (row (pack (-1) (-2) (-2) 0 0) (pack 1 1 0 0 0) (pack (-1) (-1) 0 0 0))
    (row 0 (pack 1 1 0 0 0) (pack (-1) (-1) 0 0 0))

private theorem reference_data : jetMatrix (fifthPowerReferenceSeed .positive) = referenceData := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem genB_data : jetMatrix [⟨1,.positive⟩] = genB := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem genBInv_data : jetMatrix [⟨1,.negative⟩] = genBInv := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem genB_inv : mul genBInv genB = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem genB_leftInv : mul genB genBInv = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem xPower_zero : xPowerData 0 = identity := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem xPower_step (n : Int) (s : Sign) :
    mul (xPowerData s.exponent) (xPowerData n) = xPowerData (s.exponent+n) := by
  funext i j
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    apply jet_ext <;> apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [xPowerData,pack,packThird,row,rows,mul,Sign.exponent,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add] <;> grind only

private theorem xSquare_data (s : Sign) :
    jetMatrix ((List.replicate 2 (foldKernelFirstWord s)).flatten) = xPowerData s.exponent := by
  funext i j
  cases s <;> rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem xRun_data (s : Sign) (n : Nat) :
    jetMatrix ((List.replicate (2*n) (foldKernelFirstWord s)).flatten) = xPowerData (s.exponent*n) := by
  induction n with
  | zero =>
    rw [show (s.exponent * ((0:Nat):Int)) = 0 by simp]
    exact xPower_zero.symm
  | succ n ih =>
    rw [show 2*(n+1) = 2+2*n by omega,← List.replicate_append_replicate,List.flatten_append,
      burauMatrix_append,xSquare_data,ih,xPower_step]
    congr 1
    simp [Int.natCast_add,Int.mul_add,Int.add_comm]

private theorem yRun_data (s : Sign) (n : Nat) :
    jetMatrix ((List.replicate n (foldKernelSecondWord s)).flatten) =
      mul (mul genB (jetMatrix ((List.replicate n (foldKernelFirstWord s)).flatten))) genBInv := by
  induction n with
  | zero =>
    change identity = mul (mul genB identity) genBInv
    rw [mul_identity,genB_leftInv]
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons,
      burauMatrix_append,ih,burauMatrix_append]
    rw [show foldKernelSecondWord s = [⟨1,.positive⟩] ++ foldKernelFirstWord s ++ [⟨1,.negative⟩] by rfl]
    simp only [burauMatrix_append,genB_data,genBInv_data,mul_assoc]
    rw [← mul_assoc genBInv genB,genB_inv,identity_mul]

private def yPowerData (n : Int) : Matrix FourthJet := mul (mul genB (xPowerData n)) genBInv

set_option maxHeartbeats 450000 in
private theorem yPower_explicit (n : Int) : yPowerData n =
    rows
      (row (pack 1 (-n) (2*n*n) (n*(1-3*n-4*n*n)) (4*n*(-1+n+4*n*n+2*n*n*n)))
        (pack 0 (-n) (2*n*(2+n)) (-n*(17+15*n+4*n*n)) (4*n*(21+25*n+12*n*n+2*n*n*n)))
        (pack 0 n (-2*n*(2+n)) (n*(17+15*n+4*n*n)) (-4*n*(21+25*n+12*n*n+2*n*n*n))))
      (row (pack 0 (-2*n) (-2*n) (2*n*(1+3*n-4*n*n)) (4*n*(-1-3*n+4*n*n)))
        (pack 1 0 (4*n*n) (-18*n*n) (16*n*n*(5+n*n)))
        (pack 0 (2*n) (-2*n) (2*n*(2+3*n+4*n*n)) (-12*n*(1+3*n+4*n*n))))
      (row (pack 0 (-n) (-2*n*n) (n*(1+3*n-4*n*n)) (-4*n*(1+n-4*n*n+2*n*n*n)))
        (pack 0 n (2*n*(n-1)) (n*(5-9*n+4*n*n)) (8*n*(-2+5*n-4*n*n+n*n*n)))
        (pack 1 n (2*n*n) (n*(-1-3*n+4*n*n)) (4*n*(1+n-4*n*n+2*n*n*n)))) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    apply jet_ext <;> apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [yPowerData,xPowerData,genB,genBInv,pack,packThird,rows,row,mul,
      jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add] <;> grind only

private theorem runJet (r : KernelRun) :
    jetMatrix ({r with copies := 2*r.copies} : KernelRun).word =
      if r.second then yPowerData r.signedCopies
      else xPowerData r.signedCopies := by
  obtain ⟨side,s,n⟩ := r
  cases side
  · exact xRun_data s n
  · rw [show ({second := true, sign := s, copies := 2*n} : KernelRun).word =
      (List.replicate (2*n) (foldKernelSecondWord s)).flatten by rfl,yRun_data,xRun_data]
    rfl

private def forwardSixTrace (a b c d e f : Int) : FourthJet :=
  trace (mul (mul (xPowerData a) (yPowerData b))
    (mul (mul (xPowerData c) (yPowerData d)) (mul (mul (xPowerData e) (yPowerData f)) referenceData)))

private def comparison (a b c d total z : Int) : Int :=
  (a*a*b+(a+c)*(a+c)*d)*(total-z)-b*c*d*(a+c)

private def fourthArea (v s total z : Int) : Int :=
  48*(1-6*s-8*v-8*s*s+16*s*total-16*total*total+6*z-4*s*z+16*total*z-8*z*z)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2600000 in
private theorem forwardSix_fourth (a b c d total z : Int) :
    3*fourth (forwardSixTrace a b c d (total-a-c) (total-b-d-z)) =
      96*forwardSixSecondCore a b c d total z-1152*comparison a b c d total z
        -24*z*(1-z)*(1+2*z-2*z*z)+
        (a*b+(a+c)*d+total*(total-b-d-z))*fourthArea (a*b+(a+c)*d) (b+d) total z := by
  simp [forwardSixTrace,fourth,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,pack,packThird,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add,
    forwardSixSecondCore,comparison,fourthArea]
  grind only

private theorem forwardSix_eq_trace (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) :
    weightedEval monomial (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e,f])) =
      forwardSixTrace a.signedCopies b.signedCopies c.signedCopies d.signedCopies e.signedCopies f.signedCopies := by
  rw [(evaluate_tracePolynomials_by (weightedEval monomial) monomial rfl
    (weightedEval_addShift monomial monomial_add) rfl rfl _).1,← burauMatrix_trace,
    squaredRunsSeed_eq_kernelRunsSeed]
  simp only [List.map_cons,List.map_nil,kernelRunsSeed,kernelRunsWord,List.append_nil,List.append_assoc,
    burauMatrix_append]
  rw [runJet a,runJet b,runJet c,runJet d,runJet e,runJet f,reference_data]
  simp [ha,hb,hc,hd,he,hf,forwardSixTrace,mul_assoc]

private theorem comparison_simplifies (a b c d e f : Int)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (zero : (a*a*b+(a+c)*(a+c)*d)*(b+d+f)-b*c*d*(a+c)=0) :
    a*a*b*(b+d+f)=(a+c)*e*d*f := by
  have expansion : (a*a*b+(a+c)*(a+c)*d)*(b+d+f)-b*c*d*(a+c) =
      a*a*b*(b+d+f)-(a+c)*e*d*f+(a+c)*d*(a*b+(a+c)*d+(a+c+e)*f) := by grind only
  rw [zero,area] at expansion
  omega

/-- The fourth derivative at one, compared with the second at minus one,
relates both totals to the middle exponents for six forward squared runs. -/
theorem squared_forward_six_run_derivative_comparison
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies*a.signedCopies*b.signedCopies*(b.signedCopies+d.signedCopies+f.signedCopies) =
      (a.signedCopies+c.signedCopies)*e.signedCopies*d.signedCopies*f.signedCopies := by
  obtain ⟨area,difference⟩ := squared_forward_six_run_moments v a b c d e f ha hb hc hd he hf factor unit
  have core := squared_forward_six_run_second_core_zero v a b c d e f ha hb hc hd he hf factor unit
  have traceEq : coefficient (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e,f])) = coefficient [(2,-1)] :=
    squaredKernel_standardTrace_of_unitJones v (kernelRunLetters [a,b,c,d,e,f]) factor unit
  have equal := weightedEval_congr monomial (congrFun traceEq)
  rw [forwardSix_eq_trace a b c d e f ha hb hc hd he hf] at equal
  have fourthEq := congrArg fourth equal
  have sample : fourth (weightedEval monomial [(2,-1)]) = 0 := by decide +kernel
  rw [sample] at fourthEq
  let total := a.signedCopies+c.signedCopies+e.signedCopies
  let z := total-(b.signedCopies+d.signedCopies+f.signedCopies)
  have ez : total-a.signedCopies-c.signedCopies = e.signedCopies := by omega
  have fz : total-b.signedCopies-d.signedCopies-z = f.signedCopies := by omega
  have zProduct : 24*z*(1-z)*(1+2*z-2*z*z)=0 := by
    change z=0 ∨ z=1 at difference
    rcases difference with hz | hz <;> simp [hz]
  have formula := forwardSix_fourth a.signedCopies b.signedCopies c.signedCopies d.signedCopies total z
  change forwardSixSecondCore a.signedCopies b.signedCopies c.signedCopies d.signedCopies total z = 0 at core
  rw [ez,fz,fourthEq,area,core,zProduct] at formula
  have zero : comparison a.signedCopies b.signedCopies c.signedCopies d.signedCopies total z = 0 := by omega
  unfold comparison at zero
  have q : total-z = b.signedCopies+d.signedCopies+f.signedCopies := by omega
  rw [q] at zero
  exact comparison_simplifies _ _ _ _ _ _ area zero

private theorem firstTotalCore (p f : Int) :
    forwardSixSecondCore (-(p*f)) (-1) (p*(1+f)) (-f) 0 1 =
      -p*f*(1+f)*(p-1)*(4*(f-1)*(p+1)+3) := by
  simp [forwardSixSecondCore]
  grind only

private theorem secondTotalCore (a b : Int) :
    forwardSixSecondCore a b (-a) ((a-1)*b) 1 1 =
      a*b*(b-1)*(a-1)*(4*(a+1)*(b+1)-3) := by
  simp [forwardSixSecondCore]
  grind only

private theorem firstTotalZeroShape (a b c d e f : Int)
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (dn : d ≠ 0) (en : e ≠ 0) (fn : f ≠ 0)
    (total : a+c+e=0) (diff : a+c+e-(b+d+f)=0 ∨ a+c+e-(b+d+f)=1)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (comparison : a*a*b*(b+d+f)=(a+c)*e*d*f)
    (core : forwardSixSecondCore a b c d (a+c+e) (a+c+e-(b+d+f))=0) :
    a = -f ∧ b = -1 ∧ c = 1+f ∧ d = -f ∧ e = -1 ∧ f ≠ -1 := by
  let p := a+c
  have pNe : p ≠ 0 := by omega
  have e_eq : e = -p := by omega
  have q : b+d+f = -1 := by
    rcases diff with zero | one
    · have hq : b+d+f=0 := by omega
      rw [hq,Int.mul_zero] at comparison
      exact False.elim (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero pNe en) dn) fn comparison.symm)
    · omega
  have force : (a*b)*(a+p*f)=0 := by
    rw [q,e_eq] at comparison
    rw [total,Int.zero_mul,Int.add_zero] at area
    change a*b+p*d=0 at area
    grind only
  have a_eq : a = -(p*f) := by
    have := (Int.mul_eq_zero.mp force).resolve_left (Int.mul_ne_zero an bn)
    omega
  have d_eq : d = b*f := by
    rw [total,Int.zero_mul,Int.add_zero] at area
    change a*b+p*d=0 at area
    have h : p*(d-b*f)=0 := by grind only
    have := (Int.mul_eq_zero.mp h).resolve_left pNe
    omega
  have fNe : f ≠ -1 := by
    intro equal
    rw [equal] at a_eq
    omega
  have b_eq : b = -1 := by
    rw [d_eq] at q
    have h : (b+1)*(f+1)=0 := by grind only
    have := (Int.mul_eq_zero.mp h).resolve_right (by omega : f+1 ≠ 0)
    omega
  have c_eq : c = p*(1+f) := by
    have p_eq : a+c=p := rfl
    grind only
  have d' : d = -f := by rw [d_eq,b_eq]; omega
  have z : a+c+e-(b+d+f)=1 := by omega
  rw [z,total,a_eq,b_eq,c_eq,d',firstTotalCore] at core
  have odd : 4*(f-1)*(p+1)+3 ≠ 0 := by rw [Int.mul_assoc]; omega
  have pEq : p=1 := by
    by_cases h : p=1
    · exact h
    exfalso
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
      (by omega : -p ≠ 0) fn) (by omega : 1+f ≠ 0)) (by omega : p-1 ≠ 0)) odd core
  have anew : a=-f := by rw [a_eq,pEq]; omega
  have cnew : c=1+f := by rw [c_eq,pEq]; omega
  exact ⟨anew,b_eq,cnew,d',by omega,fNe⟩

private theorem secondTotalZeroShape (a b c d e f : Int)
    (an : a ≠ 0) (bn : b ≠ 0) (dn : d ≠ 0) (en : e ≠ 0) (fn : f ≠ 0)
    (total : b+d+f=0) (diff : a+c+e-(b+d+f)=0 ∨ a+c+e-(b+d+f)=1)
    (area : a*b+(a+c)*d+(a+c+e)*f=0)
    (comparison : a*a*b*(b+d+f)=(a+c)*e*d*f)
    (core : forwardSixSecondCore a b c d (a+c+e) (a+c+e-(b+d+f))=0) :
    b=1 ∧ c = -a ∧ d=a-1 ∧ e=1 ∧ f = -a ∧ a ≠ 1 := by
  rw [total,Int.mul_zero] at comparison
  have pZero : a+c=0 := by
    by_cases h : a+c=0
    · exact h
    exact False.elim (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero h en) dn) fn comparison.symm)
  have P : a+c+e=1 := by omega
  have e_eq : e=1 := by omega
  have c_eq : c = -a := by omega
  rw [P,pZero,Int.zero_mul,Int.add_zero,Int.one_mul] at area
  have f_eq : f = -(a*b) := by omega
  have d_eq : d = (a-1)*b := by grind only
  have aNe : a ≠ 1 := by
    intro h
    simp [h,d_eq] at dn
  have z : a+c+e-(b+d+f)=1 := by omega
  rw [z,P,c_eq,d_eq,secondTotalCore] at core
  have odd : 4*(a+1)*(b+1)-3 ≠ 0 := by rw [Int.mul_assoc]; omega
  have b_eq : b=1 := by
    by_cases h : b=1
    · exact h
    exfalso
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero an bn)
      (by omega : b-1 ≠ 0)) (by omega : a-1 ≠ 0)) odd core
  have dnew : d=a-1 := by rw [d_eq,b_eq]; omega
  have fnew : f = -a := by rw [f_eq,b_eq]; omega
  exact ⟨b_eq,c_eq,dnew,e_eq,fnew,aNe⟩


/-- In a unit-Jones seed with six forward nonempty squared runs, both
signed generator totals are nonzero. -/
theorem squared_forward_six_run_totals_ne_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (dpos : 0 < d.copies) (epos : 0 < e.copies) (fpos : 0 < f.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies+c.signedCopies+e.signedCopies ≠ 0 ∧ b.signedCopies+d.signedCopies+f.signedCopies ≠ 0 := by
  obtain ⟨area,diff⟩ := squared_forward_six_run_moments v a b c d e f ha hb hc hd he hf factor unit
  have core := squared_forward_six_run_second_core_zero v a b c d e f ha hb hc hd he hf factor unit
  have compare := squared_forward_six_run_derivative_comparison v a b c d e f ha hb hc hd he hf factor unit
  have thirdEq := squared_forward_six_run_third_zero v a b c d e f ha hb hc hd he hf factor unit
  have an := a.signedCopies_ne_zero apos
  have bn := b.signedCopies_ne_zero bpos
  have cn := c.signedCopies_ne_zero cpos
  have dn := d.signedCopies_ne_zero dpos
  have en := e.signedCopies_ne_zero epos
  have fn := f.signedCopies_ne_zero fpos
  constructor
  · intro total
    obtain ⟨av,bv,cv,dv,ev,fne⟩ := firstTotalZeroShape _ _ _ _ _ _ an bn cn dn en fn total diff area compare core
    rw [av,bv,cv,dv,ev,forwardSixThirdScaled_firstTotalZero] at thirdEq
    have odd : 2*f.signedCopies-1 ≠ 0 := by omega
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
      (by decide : (248832:Int) ≠ 0) fn) fn) odd) (by omega : f.signedCopies+1 ≠ 0) thirdEq
  · intro total
    obtain ⟨bv,cv,dv,ev,fv,ane⟩ := secondTotalZeroShape _ _ _ _ _ _ an bn dn en fn total diff area compare core
    rw [bv,cv,dv,ev,fv,forwardSixThirdScaled_secondTotalZero] at thirdEq
    have odd : 2*a.signedCopies+1 ≠ 0 := by omega
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
      (by decide : (248832:Int) ≠ 0) an) an) odd) (by omega : a.signedCopies-1 ≠ 0) thirdEq

/-- Six alternating squared runs with a zero generator total are excluded
for the mirrored reference as well. -/
theorem mirrored_squared_forward_six_run_totals_ne_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (dpos : 0 < d.copies) (epos : 0 < e.copies) (fpos : 0 < f.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies+c.signedCopies+e.signedCopies ≠ 0 ∧ b.signedCopies+d.signedCopies+f.signedCopies ≠ 0 :=
  squared_forward_six_run_totals_ne_zero (v.map Crossing.mirror) a b c d e f ha hb hc hd he hf
    apos bpos cpos dpos epos fpos factor (normalized_fifthPower_mirror_unit v unit)

/-- For six forward squared runs with unit Jones, either the original
factor or its dual has both totals positive and vanishing computed
boundary coefficient. The seed of the latter factor also has unit Jones. -/
theorem squared_forward_six_positive_totals_reduction
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let target := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual]
    (0 < a.signedCopies+c.signedCopies+e.signedCopies ∧
      0 < b.signedCopies+d.signedCopies+f.signedCopies ∧ squaredForwardRunTopCoefficient a [b,c,d,e,f] = 0) ∨
    (0 < f.dual.signedCopies+d.dual.signedCopies+b.dual.signedCopies ∧
      0 < e.dual.signedCopies+c.dual.signedCopies+a.dual.signedCopies ∧
      squaredForwardRunTopCoefficient f.dual [e.dual,d.dual,c.dual,b.dual,a.dual] = 0 ∧
      jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 target).flatten⟩ = oneCoefficient) := by
  obtain ⟨_,difference⟩ := squared_forward_six_run_moments v a b c d e f ha hb hc hd he hf factor unit
  obtain ⟨xn,yn⟩ := squared_forward_six_run_totals_ne_zero v a b c d e f ha hb hc hd he hf
    (positive a (by simp)) (positive b (by simp)) (positive c (by simp)) (positive d (by simp))
    (positive e (by simp)) (positive f (by simp)) factor unit
  by_cases xpos : 0 < a.signedCopies+c.signedCopies+e.signedCopies
  · refine .inl ⟨xpos,by omega,?_⟩
    have alt : Alternating a [b,c,d,e,f] :=
      .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
        (.next (by simp [hd,he]) (.next (by simp [he,hf]) .last))))
    exact squared_forward_unitJones_top_coefficient_zero v a [b,c,d,e,f] alt ha hf positive factor unit
  · let target := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual]
    have yneg : b.signedCopies+d.signedCopies+f.signedCopies < 0 := by omega
    have cycle : ArtinWord.Cyclic (ArtinWord.ofWord v) (ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f])) :=
      factor ▸ .refl _
    have sourceUnit := (jonesCoefficient_markov
      (signedFullTwist_power_markov_of_cyclic cycle (-2) 5)).symm.trans unit
    have targetUnit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 target).flatten⟩ = oneCoefficient :=
      (squaredRunsSeed_dual_unitJones [a,b,c,d,e,f]).mp sourceUnit
    have alt : Alternating f.dual [e.dual,d.dual,c.dual,b.dual,a.dual] :=
      .next (by simp [KernelRun.dual,hf,he]) (.next (by simp [KernelRun.dual,he,hd])
        (.next (by simp [KernelRun.dual,hd,hc]) (.next (by simp [KernelRun.dual,hc,hb])
          (.next (by simp [KernelRun.dual,hb,ha]) .last))))
    have dualPositive : ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual], 0 < r.copies := by
      intro r mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact positive f (by simp)
      · exact positive e (by simp)
      · exact positive d (by simp)
      · exact positive c (by simp)
      · exact positive b (by simp)
      · exact positive a (by simp)
    have coeff := squared_forward_unitJones_top_coefficient_zero target f.dual [e.dual,d.dual,c.dual,b.dual,a.dual] alt
      (by simp [KernelRun.dual,hf]) (by change a.dual.second = true; simp [KernelRun.dual,ha]) dualPositive rfl targetUnit
    exact .inr ⟨by simp only [KernelRun.dual_signedCopies]; omega,
      by simp only [KernelRun.dual_signedCopies]; omega, coeff, targetUnit⟩

/-- The first five coefficients of the computed upper band vanish for
unit Jones in the forward six-run order. -/
theorem squared_forward_six_unitJones_band_coefficient_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (k : Nat) (within : k < 5) : squaredForwardRunBandCoefficient a [b,c,d,e,f] k = 0 := by
  have alt : Alternating a [b,c,d,e,f] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) .last))))
  have count : firstGeneratorRunCount [a,b,c,d,e,f] = 3 := by
    simp [firstGeneratorRunCount,ha,hb,hc,hd,he,hf]
  exact squared_forward_unitJones_band_coefficient_zero v a [b,c,d,e,f] alt ha hf positive factor unit k
    (by simpa only [count] using within)

/-- The same six-run coefficient restrictions hold for the mirrored seed. -/
theorem mirrored_squared_forward_six_unitJones_band_coefficient_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient)
    (k : Nat) (within : k < 5) : squaredForwardRunBandCoefficient a [b,c,d,e,f] k = 0 :=
  squared_forward_six_unitJones_band_coefficient_zero (v.map Crossing.mirror) a b c d e f ha hb hc hd he hf
    positive factor (normalized_fifthPower_mirror_unit v unit) k within

/-- The forward six-run necessary condition is a five-entry computation
using only signs and copy counts truncated at four squares. -/
theorem squared_forward_six_unitJones_capped_band_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    squaredForwardRunBandCoefficients (a.capCopies 4) ([b,c,d,e,f].map fun r => r.capCopies 4) 5 =
      Vector.replicate 5 0 := by
  have cap := squaredForwardRunBandCoefficients_cap a [b,c,d,e,f] 5
  change squaredForwardRunBandCoefficients (a.capCopies 4) ([b,c,d,e,f].map fun r => r.capCopies 4) 5 = _ at cap
  rw [cap]
  apply Vector.ext
  intro k inside
  rw [squaredForwardRunBandCoefficients_get _ _ _ _ inside,Vector.getElem_replicate]
  exact squared_forward_six_unitJones_band_coefficient_zero v a b c d e f ha hb hc hd he hf positive factor unit k inside

/-- The first four coefficients at the lower end of the cleared trace
vanish under unit Jones. This uses run lengths capped at three squares. -/
theorem squared_forward_six_unitJones_capped_lower_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    squaredForwardRunLowerCoefficients (a.capCopies 3) ([b,c,d,e,f].map fun r => r.capCopies 3) 4 =
      Vector.replicate 4 0 := by
  have alt : Alternating a [b,c,d,e,f] :=
    .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
      (.next (by simp [hd,he]) (.next (by simp [he,hf]) .last))))
  have cap := squaredForwardRunLowerCoefficients_cap a [b,c,d,e,f] 4
  change squaredForwardRunLowerCoefficients (a.capCopies 3) ([b,c,d,e,f].map fun r => r.capCopies 3) 4 = _ at cap
  rw [cap]
  apply Vector.ext
  intro k inside
  rw [Vector.getElem_replicate]
  exact squared_forward_unitJones_lower_coefficient_zero v a [b,c,d,e,f] alt ha hf positive factor unit 4 k inside
    (by simpa [firstGeneratorRunCount,ha,hb,hc,hd,he,hf] using (show k+3 < 7 by omega))

/-- The same lower band vanishes for the mirrored reference. -/
theorem mirrored_squared_forward_six_unitJones_capped_lower_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    squaredForwardRunLowerCoefficients (a.capCopies 3) ([b,c,d,e,f].map fun r => r.capCopies 3) 4 =
      Vector.replicate 4 0 :=
  squared_forward_six_unitJones_capped_lower_zero (v.map Crossing.mirror) a b c d e f ha hb hc hd he hf
    positive factor (normalized_fifthPower_mirror_unit v unit)

end Jones.TL₄.FoldKernelTransfer
