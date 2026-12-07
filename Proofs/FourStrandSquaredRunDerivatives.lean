import Proofs.FourStrandFoldKernelRunMoments
import Proofs.FourStrandSecondTraceTransfer

/-!
# Minus-one Burau derivatives for squared runs

The first three derivatives of each signed power of a squared kernel
generator are polynomial in its exponent. Scaled derivatives keep
these polynomials integral. The resulting trace identities give
additional obstructions for words with four or five squared runs.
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

-- The three dual-number directions scale by 1, 3, and 12.
-- Here y is three times the second derivative and z is four times the third.
private def scaled (v x y z : Int) : ThirdJet :=
  ⟨⟨⟨v,x⟩,⟨3*x,y⟩⟩,⟨⟨12*x,4*y⟩,⟨12*y,9*z⟩⟩⟩

private def scaledMonomial (e : Int) : ThirdJet :=
  scaled (minusOneSign e) (-e*minusOneSign e) (3*e*(e-1)*minusOneSign e)
    (-4*e*(e-1)*(e-2)*minusOneSign e)

private def second (jet : ThirdJet) : Int := jet.value.slope.slope
private def third (jet : ThirdJet) : Int := jet.slope.slope.slope

private theorem scaledMonomial_add (a b : Int) : scaledMonomial (a+b) = scaledMonomial a*scaledMonomial b := by
  apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [scaledMonomial,scaled,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul,minusOneSign_add] <;> grind only

local notation "jetMatrix" => burauMatrix (scaledMonomial 1) (scaledMonomial (-1))

private def row (a b c : ThirdJet) (j : Fin 3) : ThirdJet := if j = 0 then a else if j = 1 then b else c
private def rows (a b c : Fin 3 → ThirdJet) (i j : Fin 3) : ThirdJet := if i = 0 then a j else if i = 1 then b j else c j

private def xPowerData (n : Int) : Matrix ThirdJet :=
  rows
    (row (scaled 1 (2*n) (12*n*n+6*n) (4*(2*n)*(2*n+1)*(2*n+2)))
      (scaled (-2*n) (-n*(2*n+1)) (-4*n*(n+1)*(2*n+1)) (-(2*n)*(2*n+1)*(2*n+2)*(2*n+3))) 0)
    (row 0 1 0)
    (row 0 (scaled (-2*n) (n*(2*n+1)) (-2*n*(2*n-1)*(2*n+1)) ((2*n)*(2*n-1)*(2*n-2)*(2*n+1)))
      (scaled 1 (-2*n) (12*n*n-6*n) (-4*(2*n)*(2*n-1)*(2*n-2))))

private def genB : Matrix ThirdJet := rows (row 1 0 0) (row (scaled (-1) 1 0 0) (scaled 1 (-1) 0 0) 1) (row 0 0 1)
private def genBInv : Matrix ThirdJet := rows (row 1 0 0) (row 1 (scaled 1 1 6 24) (scaled (-1) (-1) (-6) (-24))) (row 0 0 1)
private def referenceData : Matrix ThirdJet :=
  rows (row (scaled (-1) 2 (-6) 0) (scaled (-1) 1 0 0) (scaled 2 (-3) 6 0))
    (row (scaled (-1) 2 (-6) 0) (scaled (-1) 1 0 0) (scaled 1 (-1) 0 0))
    (row 0 (scaled (-1) 1 0 0) (scaled 1 (-1) 0 0))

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
    apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [xPowerData,scaled,row,rows,mul,Sign.exponent,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add] <;> grind only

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

private def yPowerData (n : Int) : Matrix ThirdJet := mul (mul genB (xPowerData n)) genBInv

-- Expanding the conjugate once keeps the subsequent trace expansions small.
private theorem yPower_explicit (n : Int) : yPowerData n =
    rows
      (row (scaled (1-2*n) (n*(1-2*n)) (2*n*(1-4*n*n)) (4*n*(1+n-4*n*n-4*n*n*n)))
        (scaled (-2*n) (-n*(3+2*n)) (-2*n*(11+12*n+4*n*n)) (-4*n*(25+35*n+20*n*n+4*n*n*n)))
        (scaled (2*n) (n*(3+2*n)) (2*n*(11+12*n+4*n*n)) (4*n*(25+35*n+20*n*n+4*n*n*n))))
      (row (scaled 0 (2*n*(2*n-1)) (6*n*(1-2*n)) (8*n*(1-n-4*n*n+4*n*n*n)))
        (scaled 1 (4*n*n) (24*n*n) (8*n*n*(11+4*n*n)))
        (scaled 0 (-2*n*(1+2*n)) (-6*n*(1+2*n)) (-8*n*(2+5*n+4*n*n+4*n*n*n))))
      (row (scaled (-2*n) (n*(1+2*n)) (2*n*(1-4*n*n)) (4*n*(1-n-4*n*n+4*n*n*n)))
        (scaled (-2*n) (n*(2*n-1)) (-4*n*(1-3*n+2*n*n)) (-4*n*(3-11*n+12*n*n-4*n*n*n)))
        (scaled (1+2*n) (-n*(1+2*n)) (-2*n*(1-4*n*n)) (-4*n*(1-n-4*n*n+4*n*n*n)))) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [yPowerData,xPowerData,genB,genBInv,scaled,rows,row,mul,
      jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add] <;> grind only

private def forwardFourData (a b c d : Int) : Matrix ThirdJet :=
  mul (mul (mul (xPowerData a) (yPowerData b)) (xPowerData c)) (yPowerData d)

private def fourEntry (a b c d : Int) : Int := second (trace (mul (forwardFourData a b c d) referenceData))

set_option maxHeartbeats 600000 in
private theorem fourEntry_of_moments (a b c d : Int) (area : a*(b+d)+c*d = 0)
    (difference : (a+c)-(b+d) = 0 ∨ (a+c)-(b+d) = 1) :
    fourEntry a b c d+6 = 96*b*c*(a-d)*(4*(a-d)+3-2*((a+c)-(b+d))) := by
  rcases difference with zero | one
  · simp [fourEntry,second,forwardFourData,trace,mul,xPowerData,yPowerData,referenceData,genB,genBInv,rows,row,scaled,jetValue_mul,
      jetValue_add,jetSlope_mul,jetSlope_add]
    grind only
  · simp [fourEntry,second,forwardFourData,trace,mul,xPowerData,yPowerData,referenceData,genB,genBInv,rows,row,scaled,jetValue_mul,
      jetValue_add,jetSlope_mul,jetSlope_add]
    grind only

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

private theorem fourEntry_eq_trace (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true) :
    second (weightedEval scaledMonomial (standardTracePolynomial (squaredRunsSeed [a,b,c,d]))) =
      fourEntry a.signedCopies b.signedCopies c.signedCopies d.signedCopies := by
  rw [(evaluate_tracePolynomials_by (weightedEval scaledMonomial) scaledMonomial rfl
    (weightedEval_addShift scaledMonomial scaledMonomial_add) rfl rfl _).1,← burauMatrix_trace,
    squaredRunsSeed_eq_kernelRunsSeed]
  simp only [List.map_cons,List.map_nil,kernelRunsSeed,kernelRunsWord,List.append_nil,List.append_assoc,
    burauMatrix_append]
  rw [runJet a,runJet b,runJet c,runJet d,reference_data]
  simp [ha,hb,hc,hd,fourEntry,forwardFourData,mul_assoc]

/-- The second derivative at minus one forces the signed outer powers to
agree in any unit-Jones example with four forward squared runs. -/
theorem squared_forward_four_run_equal_end_exponents
    (v : BraidWord 3) (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true)
    (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies = d.signedCopies := by
  obtain ⟨area,difference⟩ := squared_forward_four_run_moments v a b c d ha hb hc hd factor unit
  have traceEq : coefficient (standardTracePolynomial (squaredRunsSeed [a,b,c,d])) = coefficient [(2,-1)] :=
    squaredKernel_standardTrace_of_unitJones v (kernelRunLetters [a,b,c,d]) factor unit
  have equal := weightedEval_congr scaledMonomial (congrFun traceEq)
  have secondEq := congrArg second equal
  have sample : second (weightedEval scaledMonomial [(2,-1)]) = -6 := by decide +kernel
  rw [fourEntry_eq_trace a b c d ha hb hc hd,sample] at secondEq
  have formula := fourEntry_of_moments _ _ _ _ area difference
  rw [secondEq] at formula
  have odd : 4*(a.signedCopies-d.signedCopies)+3-
      2*((a.signedCopies+c.signedCopies)-(b.signedCopies+d.signedCopies)) ≠ 0 := by omega
  by_cases equal : a.signedCopies = d.signedCopies
  · exact equal
  exfalso
  have product := Int.mul_ne_zero (Int.mul_ne_zero
    (Int.mul_ne_zero (Int.mul_ne_zero (by decide : (96:Int) ≠ 0) (b.signedCopies_ne_zero bpos))
      (c.signedCopies_ne_zero cpos)) (by omega : a.signedCopies-d.signedCopies ≠ 0)) odd
  exact product formula.symm

private def forwardFiveTrace (a b c d e : Int) : ThirdJet :=
  trace (mul (mul (xPowerData a) (yPowerData b))
    (mul (mul (xPowerData c) (yPowerData d)) (mul (xPowerData e) referenceData)))

-- Multiple of the ordered-pair count in the second derivative.
private def areaMultiplier (x y b c z : Int) : Int :=
  48*(-5-6*(x-y)+4*z-8*(x*x+y*y)+20*x*y-12*b*c+12*(x-y)*z-4*z*z)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1100000 in
private theorem forwardFive_second (a b c d z : Int) :
    second (forwardFiveTrace a b c d (b+d-a-c+z))+6 =
      96*b*c*(d-a)*(4*(b+2*d-c-2*a)-3+6*z)+24*z*(1-z)+
        (a*(b+d)+c*d)*areaMultiplier (a+c) (b+d) b c z := by
  simp [forwardFiveTrace,second,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add,areaMultiplier]
  grind only

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1100000 in
private theorem forwardFive_third (a b z : Int) :
    third (forwardFiveTrace a b (-(a+b)) a (a+2*b+z)) =
      6912*a*a*b*(a+b)*(5+14*(1-2*z)*(a+2*b)-32*a*a-72*a*b-72*b*b)+
        72*z*(1-z)*(1152*a*a*b*(a+b)-(1-2*z)*(1-2*z)) := by
  simp [forwardFiveTrace,third,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add]
  grind only

private theorem forwardFive_eq_trace (a b c d e : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) :
    weightedEval scaledMonomial (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e])) =
      forwardFiveTrace a.signedCopies b.signedCopies c.signedCopies d.signedCopies e.signedCopies := by
  rw [(evaluate_tracePolynomials_by (weightedEval scaledMonomial) scaledMonomial rfl
    (weightedEval_addShift scaledMonomial scaledMonomial_add) rfl rfl _).1,← burauMatrix_trace,
    squaredRunsSeed_eq_kernelRunsSeed]
  simp only [List.map_cons,List.map_nil,kernelRunsSeed,kernelRunsWord,List.append_nil,List.append_assoc,
    burauMatrix_append]
  rw [runJet a,runJet b,runJet c,runJet d,runJet e,reference_data]
  simp [ha,hb,hc,hd,he,forwardFiveTrace,mul_assoc]

private theorem forwardFiveTrace_ne_of_moments (a b c d e : Int)
    (an : a ≠ 0) (bn : b ≠ 0) (cn : c ≠ 0) (area : a*(b+d)+c*d=0)
    (difference : (a+c+e)-(b+d)=0 ∨ (a+c+e)-(b+d)=1) :
    forwardFiveTrace a b c d e ≠ weightedEval scaledMonomial [(2,-1)] := by
  intro equal
  let z := (a+c+e)-(b+d)
  have ez : e = b+d-a-c+z := by omega
  have zProduct : z*(1-z)=0 := by
    change z=0 ∨ z=1 at difference
    rcases difference with hz | hz <;> simp [hz]
  have secondEq := congrArg second equal
  have secondSample : second (weightedEval scaledMonomial [(2,-1)]) = -6 := by decide +kernel
  rw [secondSample,ez] at secondEq
  have factor := forwardFive_second a b c d z
  rw [secondEq,area] at factor
  have zero : 96*b*c*(d-a)*(4*(b+2*d-c-2*a)-3+6*z) = 0 := by
    have hz : 24*z*(1-z)=0 := by grind only
    simpa [hz] using factor.symm
  have outer : d = a := by
    by_cases same : d = a
    · exact same
    have odd : 4*(b+2*d-c-2*a)-3+6*z ≠ 0 := by omega
    exfalso
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
      (Int.mul_ne_zero (by decide : (96:Int) ≠ 0) bn) cn) (by omega : d-a ≠ 0)) odd zero
  have rest : b+c+d=0 := by
    have product : a*(b+c+d)=0 := by rw [outer] at area ⊢; grind only
    exact (Int.mul_eq_zero.mp product).resolve_left an
  have middle : c = -(a+b) := by omega
  have ending : e = a+2*b+z := by omega
  have thirdEq := congrArg third equal
  have thirdSample : third (weightedEval scaledMonomial [(2,-1)]) = 0 := by decide +kernel
  rw [thirdSample,outer,middle,ending,forwardFive_third] at thirdEq
  have correction : 72*z*(1-z)*(1152*a*a*b*(a+b)-(1-2*z)*(1-2*z))=0 := by grind only
  rw [correction,Int.add_zero] at thirdEq
  have odd : 5+14*(1-2*z)*(a+2*b)-32*a*a-72*a*b-72*b*b ≠ 0 := by
    have parity : 5+14*(1-2*z)*(a+2*b)-32*a*a-72*a*b-72*b*b =
        5+2*(7*(1-2*z)*(a+2*b)-16*a*a-36*a*b-36*b*b) := by grind only
    omega
  exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
    (by decide : (6912:Int) ≠ 0) an) an) bn) (by omega : a+b ≠ 0)) odd thirdEq

/-- Five nonempty alternating squared runs beginning with the first
kernel generator cannot give a unit-Jones normalized fifth power. -/
theorem normalized_fifthPower_not_unitJones_of_squared_forward_five_runs
    (v : BraidWord 3) (a b c d e : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false)
    (apos : 0 < a.copies) (bpos : 0 < b.copies) (cpos : 0 < c.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  obtain ⟨area,difference⟩ := squared_forward_five_run_moments v a b c d e ha hb hc hd he factor unit
  have traceEq : coefficient (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e])) = coefficient [(2,-1)] :=
    squaredKernel_standardTrace_of_unitJones v (kernelRunLetters [a,b,c,d,e]) factor unit
  have equal := weightedEval_congr scaledMonomial (congrFun traceEq)
  rw [forwardFive_eq_trace a b c d e ha hb hc hd he] at equal
  exact forwardFiveTrace_ne_of_moments _ _ _ _ _ (a.signedCopies_ne_zero apos)
    (b.signedCopies_ne_zero bpos) (c.signedCopies_ne_zero cpos) area difference equal

/-- The polynomial part of the second derivative at minus one for six
forward squared runs after eliminating the ordered-pair count. -/
def forwardSixSecondCore (a b c d total z : Int) : Int :=
  let p := a+c
  let v := a*b+p*d
  let l := a*a*b+p*p*d
  let h := a*a*a*b+p*p*p*d
  let w := b*c*d
  4*(v*v-h-w*(3*p+2*b+d)+3*total*(l+w))-3*(l+w-2*total*v)
    -z*((3+2*z+4*(b+d))*v+6*(l+w))

private def forwardSixTrace (a b c d e f : Int) : ThirdJet :=
  trace (mul (mul (xPowerData a) (yPowerData b))
    (mul (mul (xPowerData c) (yPowerData d)) (mul (mul (xPowerData e) (yPowerData f)) referenceData)))

private def forwardSixSecondArea (v s total z : Int) : Int :=
  48*(-5-6*s-12*v-8*s*s-4*s*total+4*total*total-2*z-4*(s+total)*z)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2000000 in
private theorem forwardSix_second (a b c d total z : Int) :
    second (forwardSixTrace a b c d (total-a-c) (total-b-d-z))+6 =
      96*forwardSixSecondCore a b c d total z+24*z*(1-z)+
      (a*b+(a+c)*d+total*(total-b-d-z))*forwardSixSecondArea (a*b+(a+c)*d) (b+d) total z := by
  simp [forwardSixTrace,second,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add,forwardSixSecondCore,forwardSixSecondArea]
  grind only

private theorem forwardSix_eq_trace (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) :
    weightedEval scaledMonomial (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e,f])) =
      forwardSixTrace a.signedCopies b.signedCopies c.signedCopies d.signedCopies e.signedCopies f.signedCopies := by
  rw [(evaluate_tracePolynomials_by (weightedEval scaledMonomial) scaledMonomial rfl
    (weightedEval_addShift scaledMonomial scaledMonomial_add) rfl rfl _).1,← burauMatrix_trace,
    squaredRunsSeed_eq_kernelRunsSeed]
  simp only [List.map_cons,List.map_nil,kernelRunsSeed,kernelRunsWord,List.append_nil,List.append_assoc,
    burauMatrix_append]
  rw [runJet a,runJet b,runJet c,runJet d,runJet e,runJet f,reference_data]
  simp [ha,hb,hc,hd,he,hf,forwardSixTrace,mul_assoc]

/-- The second derivative at minus one gives a quartic constraint on
unit-Jones seeds with six forward squared runs. -/
theorem squared_forward_six_run_second_core_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let total := a.signedCopies+c.signedCopies+e.signedCopies
    let z := total-(b.signedCopies+d.signedCopies+f.signedCopies)
    forwardSixSecondCore a.signedCopies b.signedCopies c.signedCopies d.signedCopies total z = 0 := by
  obtain ⟨area,difference⟩ := squared_forward_six_run_moments v a b c d e f ha hb hc hd he hf factor unit
  have traceEq : coefficient (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e,f])) = coefficient [(2,-1)] :=
    squaredKernel_standardTrace_of_unitJones v (kernelRunLetters [a,b,c,d,e,f]) factor unit
  have equal := weightedEval_congr scaledMonomial (congrFun traceEq)
  rw [forwardSix_eq_trace a b c d e f ha hb hc hd he hf] at equal
  have secondEq := congrArg second equal
  have sample : second (weightedEval scaledMonomial [(2,-1)]) = -6 := by decide +kernel
  rw [sample] at secondEq
  let total := a.signedCopies+c.signedCopies+e.signedCopies
  let z := total-(b.signedCopies+d.signedCopies+f.signedCopies)
  have ez : total-a.signedCopies-c.signedCopies = e.signedCopies := by omega
  have fz : total-b.signedCopies-d.signedCopies-z = f.signedCopies := by omega
  have zProduct : 24*z*(1-z)=0 := by
    change z=0 ∨ z=1 at difference
    rcases difference with hz | hz <;> simp [hz]
  have formula := forwardSix_second a.signedCopies b.signedCopies c.signedCopies d.signedCopies total z
  rw [ez,fz,secondEq,area,zProduct] at formula
  have product : 96*forwardSixSecondCore a.signedCopies b.signedCopies c.signedCopies d.signedCopies total z = 0 := by
    simpa using formula.symm
  exact (Int.mul_eq_zero.mp product).resolve_left (by decide)

/-- Thirty-six times the third derivative at minus one for six forward
squared runs of the given signed exponents. -/
def forwardSixThirdScaled (a b c d e f : Int) : Int := third (forwardSixTrace a b c d e f)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2300000 in
/-- The third derivative for the exponents forced by the first total
being zero and all preceding derivative constraints. -/
theorem forwardSixThirdScaled_firstTotalZero (f : Int) :
    forwardSixThirdScaled (-f) (-1) (1+f) (-f) (-1) f = 248832*f*f*(2*f-1)*(f+1) := by
  simp [forwardSixThirdScaled,forwardSixTrace,third,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add]
  grind only

set_option maxRecDepth 3500 in
set_option maxHeartbeats 2300000 in
/-- The third derivative for the exponents forced by the second total
being zero and all preceding derivative constraints. -/
theorem forwardSixThirdScaled_secondTotalZero (a : Int) :
    forwardSixThirdScaled a 1 (-a) (a-1) 1 (-a) = 248832*a*a*(2*a+1)*(a-1) := by
  simp [forwardSixThirdScaled,forwardSixTrace,third,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add]
  grind only

/-- Unit Jones forces the third trace derivative at minus one to vanish. -/
theorem squared_forward_six_run_third_zero
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    forwardSixThirdScaled a.signedCopies b.signedCopies c.signedCopies d.signedCopies e.signedCopies f.signedCopies = 0 := by
  have traceEq : coefficient (standardTracePolynomial (squaredRunsSeed [a,b,c,d,e,f])) = coefficient [(2,-1)] :=
    squaredKernel_standardTrace_of_unitJones v (kernelRunLetters [a,b,c,d,e,f]) factor unit
  have equal := weightedEval_congr scaledMonomial (congrFun traceEq)
  rw [forwardSix_eq_trace a b c d e f ha hb hc hd he hf] at equal
  have thirdEq := congrArg third equal
  have sample : third (weightedEval scaledMonomial [(2,-1)]) = 0 := by decide +kernel
  exact thirdEq.trans sample

private def signedSquaredRunJet (runs : List (Bool × Int)) : Matrix ThirdJet :=
  runs.foldr (fun (side,n) tail => mul (if side then yPowerData n else xPowerData n) tail) referenceData

/-- Three times the second derivative of the standard trace at minus one,
computed directly from signed square exponents. -/
def signedSquaredRunSecondScaled (runs : List (Bool × Int)) : Int := second (trace (signedSquaredRunJet runs))

/-- Thirty-six times the third derivative of the standard trace at minus
one, computed directly from signed square exponents. -/
def signedSquaredRunThirdScaled (runs : List (Bool × Int)) : Int := third (trace (signedSquaredRunJet runs))

private def projectSecond (a : ThirdJet) : SecondTraceJet Int :=
  ⟨a.value.value.value, a.value.value.slope, a.value.slope.value, a.value.slope.slope⟩

private def projectMatrix (m : Matrix ThirdJet) : SecondTraceJet.Matrix Int :=
  Vector.ofFn fun i : Fin 3 => Vector.ofFn fun j : Fin 3 => projectSecond (m i j)

private theorem projectMatrix_mul (a b : Matrix ThirdJet) :
    projectMatrix (mul a b) = SecondTraceJet.mulMatrix (projectMatrix a) (projectMatrix b) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  simp only [projectMatrix, SecondTraceJet.mulMatrix, Vector.getElem_ofFn]
  rfl

private theorem projectMatrix_first (n : Int) :
    projectMatrix (xPowerData n) = SecondTraceJet.firstRun id n := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have ri : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have rj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases ri with rfl | rfl | rfl <;> rcases rj with rfl | rfl | rfl <;>
    simp [projectMatrix, projectSecond, xPowerData, rows, row, scaled,
      SecondTraceJet.firstRun, SecondTraceJet.entry, Int.neg_one_mul]

private theorem projectMatrix_second (n : Int) :
    projectMatrix (yPowerData n) = SecondTraceJet.secondRun id n := by
  rw [yPower_explicit]
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have ri : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have rj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases ri with rfl | rfl | rfl <;> rcases rj with rfl | rfl | rfl <;>
    simp [projectMatrix, projectSecond, rows, row, scaled,
      SecondTraceJet.secondRun, SecondTraceJet.entry, Int.neg_one_mul]

private theorem projectMatrix_ref : projectMatrix referenceData = SecondTraceJet.reference id := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  have ri : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have rj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases ri with rfl | rfl | rfl <;> rcases rj with rfl | rfl | rfl <;> rfl

private theorem projectMatrix_runs (runs : List (Bool × Int)) :
    projectMatrix (signedSquaredRunJet runs) = SecondTraceJet.transfer id runs := by
  induction runs with
  | nil => exact projectMatrix_ref
  | cons r rs ih =>
    obtain ⟨side,n⟩ := r
    change projectMatrix (mul (if side then yPowerData n else xPowerData n) (signedSquaredRunJet rs)) =
      SecondTraceJet.mulMatrix (if side then SecondTraceJet.secondRun id n else SecondTraceJet.firstRun id n)
        (SecondTraceJet.transfer id rs)
    rw [projectMatrix_mul, ih]
    cases side <;> simp [projectMatrix_first, projectMatrix_second]

/-- The second-order transfer over integers computes the scaled derivative. -/
theorem signedSquaredRunSecondScaled_eq_transfer (runs : List (Bool × Int)) :
    signedSquaredRunSecondScaled runs = SecondTraceJet.traceSecond id runs := by
  unfold SecondTraceJet.traceSecond
  rw [← projectMatrix_runs]
  simp only [projectMatrix, Vector.getElem_ofFn]
  rfl

private theorem signedSquaredRunJet_eq (runs : List KernelRun) :
    jetMatrix (squaredRunsSeed runs) = signedSquaredRunJet (runs.map fun r => (r.second,r.signedCopies)) := by
  induction runs with
  | nil => exact reference_data
  | cons r rest ih =>
    rw [squaredRunsSeed_eq_kernelRunsSeed] at ih ⊢
    simp only [kernelRunsSeed,List.map_cons,kernelRunsWord,List.append_assoc] at ih ⊢
    rw [burauMatrix_append,runJet,ih]
    rfl

private theorem signedSquaredRunTraceJet_of_unitJones (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    trace (signedSquaredRunJet (runs.map fun r => (r.second,r.signedCopies))) =
      weightedEval scaledMonomial [(2,-1)] := by
  have traceEq := squaredKernel_standardTrace_of_unitJones v (kernelRunLetters runs) factor unit
  have equal := weightedEval_congr scaledMonomial (congrFun traceEq)
  change weightedEval scaledMonomial (standardTracePolynomial (squaredRunsSeed runs)) = _ at equal
  rw [(evaluate_tracePolynomials_by (weightedEval scaledMonomial) scaledMonomial rfl
    (weightedEval_addShift scaledMonomial scaledMonomial_add) rfl rfl _).1,← burauMatrix_trace,
    signedSquaredRunJet_eq] at equal
  exact equal

/-- Every squared-generator factor with unit Jones has the target second
trace derivative, regardless of the number and order of its runs. -/
theorem signedSquaredRunSecondScaled_of_unitJones (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    signedSquaredRunSecondScaled (runs.map fun r => (r.second,r.signedCopies)) = -6 := by
  have sample : second (weightedEval scaledMonomial [(2,-1)]) = -6 := by decide +kernel
  exact (congrArg second (signedSquaredRunTraceJet_of_unitJones v runs factor unit)).trans sample

/-- Unit Jones forces the third trace derivative to vanish for any
finite list of signed squared runs. -/
theorem signedSquaredRunThirdScaled_of_unitJones (v : BraidWord 3) (runs : List KernelRun)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed runs))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    signedSquaredRunThirdScaled (runs.map fun r => (r.second,r.signedCopies)) = 0 := by
  have sample : third (weightedEval scaledMonomial [(2,-1)]) = 0 := by decide +kernel
  exact (congrArg third (signedSquaredRunTraceJet_of_unitJones v runs factor unit)).trans sample

private theorem equalPowerSeven_transform (n c d : Int) :
    signedSquaredRunSecondScaled [(false,1),(true,n),(false,c),(true,d),(false,n),
      (true,-1),(false,1)] + 6 =
      second (trace (mul (yPowerData n) (mul (mul (xPowerData c) (yPowerData d))
        (mul (xPowerData n) (mul (yPowerData (-1)) (mul (xPowerData 1) (mul referenceData (xPowerData 1)))))))) + 6 := by
  simp only [signedSquaredRunSecondScaled,signedSquaredRunJet,List.foldr_cons,List.foldr_nil,
    Bool.false_eq_true,ite_false,ite_true]
  rw [trace_mul_comm (xPowerData 1)]
  simp only [mul_assoc]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3000 in
private theorem equalPowerSeven_first (n : Int) :
    signedSquaredRunSecondScaled [(false,1),(true,n),(false,-1),(true,1),(false,n),
      (true,-1),(false,1)] + 6 = 576*n*n := by
  rw [equalPowerSeven_transform]
  simp [second,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add]
  grind only

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3000 in
private theorem equalPowerSeven_second (n : Int) :
    signedSquaredRunSecondScaled [(false,1),(true,n),(false,-1),(true,2),(false,n),
      (true,-1),(false,1)] + 6 = 576*n*(n+1) := by
  rw [equalPowerSeven_transform]
  simp [second,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add]
  grind only

set_option maxHeartbeats 850000 in
set_option maxRecDepth 3000 in
private theorem equalPowerSeven_third (n : Int) :
    signedSquaredRunSecondScaled [(false,1),(true,n),(false,-2),(true,1),(false,n),
      (true,-1),(false,1)] + 6 = 576*n*(n-1) := by
  rw [equalPowerSeven_transform]
  simp [second,trace,mul,xPowerData,yPower_explicit,referenceData,
    rows,row,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add]
  grind only

/-- The second trace derivative excludes the three equal-power families
when the common signed exponent has magnitude at least three. -/
theorem equalPowerSeven_second_ne_target (n c d : Int) (long : 2 < n.natAbs)
    (shape : (c = -1 ∧ d = 1) ∨ (c = -1 ∧ d = 2) ∨ (c = -2 ∧ d = 1)) :
    signedSquaredRunSecondScaled [(false,1),(true,n),(false,c),(true,d),(false,n),
      (true,-1),(false,1)] ≠ -6 := by
  intro target
  have nn : n ≠ 0 := by intro eq; simp [eq] at long
  rcases shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have eq := equalPowerSeven_first n
    rw [target] at eq
    exact Int.mul_ne_zero (Int.mul_ne_zero (by decide : (576 : Int) ≠ 0) nn) nn eq.symm
  · have eq := equalPowerSeven_second n
    rw [target] at eq
    have nonzero : n+1 ≠ 0 := by
      intro zero
      have : n = -1 := by omega
      simp [this] at long
    exact Int.mul_ne_zero (Int.mul_ne_zero (by decide : (576 : Int) ≠ 0) nn) nonzero eq.symm
  · have eq := equalPowerSeven_third n
    rw [target] at eq
    have nonzero : n-1 ≠ 0 := by
      intro zero
      have : n = 1 := by omega
      simp [this] at long
    exact Int.mul_ne_zero (Int.mul_ne_zero (by decide : (576 : Int) ≠ 0) nn) nonzero eq.symm

end Jones.TL₄.FoldKernelTransfer
