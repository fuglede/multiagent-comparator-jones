import Proofs.FourStrandThirdTraceTransfer
import Proofs.FourStrandSquaredRunDerivatives

/-!
# Agreement of the two third-order Burau transfers

The private nested-jet matrices are restated here to compare their
entries with the stored transfer. Definitional equality checks that
the restatement computes `signedSquaredRunThirdScaled`.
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

private def third (jet : ThirdJet) : Int := jet.slope.slope.slope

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

private def signedSquaredRunJet (runs : List (Bool × Int)) : Matrix ThirdJet :=
  runs.foldr (fun (side,n) tail => mul (if side then yPowerData n else xPowerData n) tail) referenceData

/-- Thirty-six times the third derivative of the standard trace at minus
one, computed directly from signed square exponents. -/
private def replayThird (runs : List (Bool × Int)) : Int := third (trace (signedSquaredRunJet runs))

private def liftThirdStored (a : ThirdTraceJet Int) : ThirdJet :=
  scaled a.value a.first a.second a.third

private theorem liftThirdStored_add (a b : ThirdTraceJet Int) :
    liftThirdStored (a.add b) = liftThirdStored a+liftThirdStored b := by
  apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [liftThirdStored,ThirdTraceJet.add,scaled,jetValue_add,jetSlope_add] <;> grind only

private theorem liftThirdStored_mul (a b : ThirdTraceJet Int) :
    liftThirdStored (ThirdTraceJet.mul id a b) = liftThirdStored a*liftThirdStored b := by
  apply jet_ext <;> apply jet_ext <;> apply jet_ext <;>
    simp [liftThirdStored,ThirdTraceJet.mul,scaled,jetValue_mul,jetValue_add,jetSlope_mul,jetSlope_add] <;>
    grind only

private def liftThirdMatrix (m : ThirdTraceJet.Matrix Int) : Matrix ThirdJet :=
  fun i j => liftThirdStored m[i.val][j.val]

private theorem liftThirdMatrix_mul (a b : ThirdTraceJet.Matrix Int) :
    liftThirdMatrix (ThirdTraceJet.mulMatrix id a b) = mul (liftThirdMatrix a) (liftThirdMatrix b) := by
  funext i j
  simp only [liftThirdMatrix,ThirdTraceJet.mulMatrix,Vector.getElem_ofFn,mul,
    liftThirdStored_add,liftThirdStored_mul]
  rfl

private theorem liftThirdMatrix_first (n : Int) :
    liftThirdMatrix (ThirdTraceJet.firstRun id n) = xPowerData n := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [liftThirdMatrix,liftThirdStored,ThirdTraceJet.firstRun,ThirdTraceJet.firstRunThird,
      SecondTraceJet.firstRun,SecondTraceJet.entry,
      xPowerData,rows,row,Int.neg_one_mul] <;> (congr 1 <;> grind only)

private theorem liftThirdMatrix_second (n : Int) :
    liftThirdMatrix (ThirdTraceJet.secondRun id n) = yPowerData n := by
  rw [yPower_explicit]
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;>
    simp [liftThirdMatrix,liftThirdStored,ThirdTraceJet.secondRun,SecondTraceJet.secondRun,SecondTraceJet.entry,
      rows,row,Int.neg_one_mul] <;> (congr 1 <;> grind only)

private theorem liftThirdMatrix_ref : liftThirdMatrix (ThirdTraceJet.reference id) = referenceData := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> rfl

private theorem liftThirdMatrix_runs (runs : List (Bool × Int)) :
    liftThirdMatrix (ThirdTraceJet.transfer id runs) = signedSquaredRunJet runs := by
  induction runs with
  | nil => exact liftThirdMatrix_ref
  | cons r rs ih =>
    obtain ⟨side,n⟩ := r
    change liftThirdMatrix (ThirdTraceJet.mulMatrix id
      (if side then ThirdTraceJet.secondRun id n else ThirdTraceJet.firstRun id n)
      (ThirdTraceJet.transfer id rs)) =
      mul (if side then yPowerData n else xPowerData n) (signedSquaredRunJet rs)
    rw [liftThirdMatrix_mul,ih]
    cases side <;> simp [liftThirdMatrix_first,liftThirdMatrix_second]

private theorem replayThird_eq_transfer (runs : List (Bool × Int)) :
    replayThird runs = ThirdTraceJet.traceThird id runs := by
  rw [replayThird,← liftThirdMatrix_runs]
  simp [ThirdTraceJet.traceThird,trace,third,liftThirdMatrix,liftThirdStored,scaled,
    jetSlope_add]
  grind only

/-- The stored third-order transfer computes the scaled Burau trace derivative. -/
theorem signedSquaredRunThirdScaled_eq_transfer (runs : List (Bool × Int)) :
    signedSquaredRunThirdScaled runs = ThirdTraceJet.traceThird id runs := by
  change replayThird runs = _
  exact replayThird_eq_transfer runs

end Jones.TL₄.FoldKernelTransfer
