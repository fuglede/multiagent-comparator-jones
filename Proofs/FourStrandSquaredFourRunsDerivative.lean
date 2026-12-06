import Proofs.FourStrandFoldKernelRunMoments

/-!
# The minus-one second derivative for four squared runs

A square of either generator has an integer polynomial expression for
its first two derivatives at minus one. We store three times the
second derivative, so the matrix entries of every signed power have
integer coefficients. Comparing with the first two moment equations
then constrains the first and final exponents of four forward runs.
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

private def scaled (v x y : Int) : SecondJet := ⟨⟨v,x⟩,⟨3*x,y⟩⟩

private def scaledMonomial (e : Int) : SecondJet :=
  scaled (minusOneSign e) (-e*minusOneSign e) (3*e*(e-1)*minusOneSign e)

private theorem scaledMonomial_add (a b : Int) : scaledMonomial (a+b) = scaledMonomial a*scaledMonomial b := by
  apply jet_ext <;> apply jet_ext <;>
    simp [scaledMonomial,scaled,jetValue_add,jetValue_mul,jetSlope_add,jetSlope_mul,minusOneSign_add] <;> grind only

local notation "jetMatrix" => burauMatrix (scaledMonomial 1) (scaledMonomial (-1))

private def row (a b c : SecondJet) (j : Fin 3) : SecondJet := if j = 0 then a else if j = 1 then b else c
private def rows (a b c : Fin 3 → SecondJet) (i j : Fin 3) : SecondJet := if i = 0 then a j else if i = 1 then b j else c j

private def xPowerData (n : Int) : Matrix SecondJet :=
  rows
    (row (scaled 1 (2*n) (12*n*n+6*n)) (scaled (-2*n) (-n*(2*n+1)) (-4*n*(n+1)*(2*n+1))) 0)
    (row 0 1 0)
    (row 0 (scaled (-2*n) (n*(2*n+1)) (-2*n*(2*n-1)*(2*n+1))) (scaled 1 (-2*n) (12*n*n-6*n)))

private def genB : Matrix SecondJet := rows (row 1 0 0) (row (scaled (-1) 1 0) (scaled 1 (-1) 0) 1) (row 0 0 1)
private def genBInv : Matrix SecondJet := rows (row 1 0 0) (row 1 (scaled 1 1 6) (scaled (-1) (-1) (-6))) (row 0 0 1)
private def referenceData : Matrix SecondJet :=
  rows (row (scaled (-1) 2 (-6)) (scaled (-1) 1 0) (scaled 2 (-3) 6))
    (row (scaled (-1) 2 (-6)) (scaled (-1) 1 0) (scaled 1 (-1) 0))
    (row 0 (scaled (-1) 1 0) (scaled 1 (-1) 0))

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
    apply jet_ext <;> apply jet_ext <;>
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
    change mul (jetMatrix ([⟨1,.positive⟩] ++ foldKernelFirstWord s ++ [⟨1,.negative⟩])) _ = _
    simp only [burauMatrix_append,genB_data,genBInv_data,mul_assoc]
    rw [← mul_assoc genBInv genB,genB_inv,identity_mul]

private def fourEntry (a b c d : Int) : Int := (trace
    (mul (mul (mul (mul (xPowerData a) (mul (mul genB (xPowerData b)) genBInv)) (xPowerData c))
      (mul (mul genB (xPowerData d)) genBInv)) referenceData)).slope.slope

set_option maxHeartbeats 600000 in
private theorem fourEntry_of_moments (a b c d : Int) (area : a*(b+d)+c*d = 0)
    (difference : (a+c)-(b+d) = 0 ∨ (a+c)-(b+d) = 1) :
    fourEntry a b c d+6 = 96*b*c*(a-d)*(4*(a-d)+3-2*((a+c)-(b+d))) := by
  rcases difference with zero | one
  · simp [fourEntry,trace,mul,xPowerData,referenceData,genB,genBInv,rows,row,scaled,jetValue_mul,
      jetValue_add,jetSlope_mul,jetSlope_add]
    grind only
  · simp [fourEntry,trace,mul,xPowerData,referenceData,genB,genBInv,rows,row,scaled,jetValue_mul,
      jetValue_add,jetSlope_mul,jetSlope_add]
    grind only

private theorem runJet (r : KernelRun) :
    jetMatrix ({r with copies := 2*r.copies} : KernelRun).word =
      if r.second then mul (mul genB (xPowerData r.signedCopies)) genBInv
      else xPowerData r.signedCopies := by
  obtain ⟨side,s,n⟩ := r
  cases side
  · exact xRun_data s n
  · rw [show ({second := true, sign := s, copies := 2*n} : KernelRun).word =
      (List.replicate (2*n) (foldKernelSecondWord s)).flatten by rfl,yRun_data,xRun_data]
    rfl

private theorem fourEntry_eq_trace (a b c d : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false) (hd : d.second = true) :
    (weightedEval scaledMonomial (standardTracePolynomial (squaredRunsSeed [a,b,c,d]))).slope.slope =
      fourEntry a.signedCopies b.signedCopies c.signedCopies d.signedCopies := by
  rw [(evaluate_tracePolynomials_by (weightedEval scaledMonomial) scaledMonomial rfl
    (weightedEval_addShift scaledMonomial scaledMonomial_add) rfl rfl _).1,← burauMatrix_trace,
    squaredRunsSeed_eq_kernelRunsSeed]
  simp only [List.map_cons,List.map_nil,kernelRunsSeed,kernelRunsWord,List.append_nil,List.append_assoc,
    burauMatrix_append]
  rw [runJet a,runJet b,runJet c,runJet d,reference_data]
  simp [ha,hb,hc,hd,fourEntry,mul_assoc]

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
  have second := congrArg (fun x : SecondJet => x.slope.slope) equal
  have sample : (weightedEval scaledMonomial [(2,-1)]).slope.slope = -6 := by decide +kernel
  rw [fourEntry_eq_trace a b c d ha hb hc hd,sample] at second
  have formula := fourEntry_of_moments _ _ _ _ area difference
  rw [second] at formula
  have odd : 4*(a.signedCopies-d.signedCopies)+3-
      2*((a.signedCopies+c.signedCopies)-(b.signedCopies+d.signedCopies)) ≠ 0 := by omega
  by_cases equal : a.signedCopies = d.signedCopies
  · exact equal
  exfalso
  have product := Int.mul_ne_zero (Int.mul_ne_zero
    (Int.mul_ne_zero (Int.mul_ne_zero (by decide : (96:Int) ≠ 0) (b.signedCopies_ne_zero bpos))
      (c.signedCopies_ne_zero cpos)) (by omega : a.signedCopies-d.signedCopies ≠ 0)) odd
  exact product formula.symm

end Jones.TL₄.FoldKernelTransfer
