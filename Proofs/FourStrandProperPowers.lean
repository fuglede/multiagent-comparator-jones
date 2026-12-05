import Proofs.FourStrandUnitConstraints
import Proofs.FourStrandSignedTwists
import Proofs.SingletonWidthReduction

/-!
# Proper powers of four-strand braids

An integer first jet retains a Laurent polynomial's value and derivative at
minus one. Cyclicity of matrix trace makes the slope of each Burau trace on an
`n`-fold concatenation an integer multiple of `n`. The unit-Jones slope
condition compares the traces and requires their difference to be a unit.
Signed full twists add an explicit correction to that difference, giving
a congruence and a coprimality condition for twisted powers.
-/

namespace Jones.TL₄

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private structure Jet where
  value : Int
  slope : Int
  deriving DecidableEq

private def jetPow (a : Jet) : Nat → Jet
  | 0 => ⟨1, 0⟩
  | n+1 =>
    let b := jetPow a n
    ⟨b.value * a.value, b.value * a.slope + b.slope * a.value⟩

private theorem jet_ext {a b : Jet} (value : a.value = b.value) (slope : a.slope = b.slope) :
    a = b := by cases a; cases b; congr

private instance : CommRing Jet where
  add a b := ⟨a.value + b.value, a.slope + b.slope⟩
  mul a b := ⟨a.value * b.value, a.value * b.slope + a.slope * b.value⟩
  neg a := ⟨-a.value, -a.slope⟩
  sub a b := ⟨a.value - b.value, a.slope - b.slope⟩
  natCast := ⟨fun n => ⟨n, 0⟩⟩
  ofNat := fun n => ⟨⟨n, 0⟩⟩
  intCast := ⟨fun n => ⟨n, 0⟩⟩
  nsmul := ⟨fun n a => ⟨n * a.value, n * a.slope⟩⟩
  zsmul := ⟨fun n a => ⟨n * a.value, n * a.slope⟩⟩
  npow := ⟨jetPow⟩
  add_zero a := jet_ext (Int.add_zero _) (Int.add_zero _)
  add_comm a b := jet_ext (Int.add_comm ..) (Int.add_comm ..)
  add_assoc a b c := jet_ext (Int.add_assoc ..) (Int.add_assoc ..)
  mul_assoc a b c := by
    apply jet_ext (Int.mul_assoc ..)
    change a.value*b.value*c.slope+(a.value*b.slope+a.slope*b.value)*c.value =
      a.value*(b.value*c.slope+b.slope*c.value)+a.slope*(b.value*c.value)
    grind
  mul_one a := jet_ext (Int.mul_one _) (by change a.value*0+a.slope*1 = a.slope; simp)
  one_mul a := jet_ext (Int.one_mul _) (by change 1*a.slope+0*a.value = a.slope; simp)
  left_distrib a b c := by
    apply jet_ext (Int.mul_add ..)
    change a.value*(b.slope+c.slope)+a.slope*(b.value+c.value) =
      a.value*b.slope+a.slope*b.value+(a.value*c.slope+a.slope*c.value)
    grind
  right_distrib a b c := by
    apply jet_ext (Int.add_mul ..)
    change (a.value+b.value)*c.slope+(a.slope+b.slope)*c.value =
      a.value*c.slope+a.slope*c.value+(b.value*c.slope+b.slope*c.value)
    grind
  zero_mul a := jet_ext (Int.zero_mul _) (by change 0*a.slope+0*a.value = 0; simp)
  mul_zero a := jet_ext (Int.mul_zero _) (by change a.value*0+a.slope*0 = 0; simp)
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := rfl
  nsmul_eq_natCast_mul n a := jet_ext rfl (by change (n : Int)*a.slope = n*a.slope+0*a.value; simp)
  neg_add_cancel a := jet_ext (Int.add_left_neg _) (Int.add_left_neg _)
  sub_eq_add_neg a b := jet_ext (Int.sub_eq_add_neg ..) (Int.sub_eq_add_neg ..)
  neg_zsmul n a := jet_ext (Int.neg_mul ..) (Int.neg_mul ..)
  intCast_neg n := rfl
  mul_comm a b := by
    apply jet_ext (Int.mul_comm ..)
    change a.value*b.slope+a.slope*b.value = b.value*a.slope+b.slope*a.value
    grind

private theorem jetSlope_mul (a b : Jet) :
    (a*b).slope = a.value*b.slope+a.slope*b.value := rfl

private def sumOver [CommRing K] (xs : List ι) (f : ι → K) : K :=
  xs.foldr (fun i s => f i+s) 0

private theorem sumOver_add [CommRing K] (xs : List ι) (f g : ι → K) :
    sumOver xs (fun i => f i+g i) = sumOver xs f+sumOver xs g := by
  induction xs with
  | nil => simp [sumOver, Semiring.add_zero]
  | cons i xs ih =>
    change f i+g i+sumOver xs (fun i => f i+g i) =
      f i+sumOver xs f+(g i+sumOver xs g)
    rw [ih]
    grind

private theorem sumOver_zero [CommRing K] (xs : List ι) :
    sumOver xs (fun _ => (0 : K)) = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change 0+sumOver xs (fun _ => (0 : K)) = 0
    rw [ih, Semiring.add_zero]

private theorem sumOver_mul [CommRing K] (xs : List ι) (f : ι → K) (c : K) :
    sumOver xs (fun i => f i*c) = sumOver xs f*c := by
  induction xs with
  | nil => simp [sumOver, Semiring.zero_mul]
  | cons i xs ih =>
    change f i*c+sumOver xs (fun i => f i*c) = (f i+sumOver xs f)*c
    rw [ih, Semiring.right_distrib]

private theorem sumOver_swap [CommRing K] (xs : List ι) (ys : List κ) (f : ι → κ → K) :
    sumOver xs (fun i => sumOver ys (f i)) = sumOver ys (fun j => sumOver xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    change 0 = sumOver ys (fun _ => (0 : K))
    rw [sumOver_zero]
  | cons i xs ih =>
    change sumOver ys (f i) + sumOver xs (fun k => sumOver ys (f k)) =
      sumOver ys (fun j => f i j + sumOver xs (fun k => f k j))
    rw [sumOver_add, ih]

private abbrev SqMatrix (ι K : Type) := ι → ι → K

private def matrixMul [CommRing K] (indices : List ι) (A B : SqMatrix ι K) : SqMatrix ι K :=
  fun i j => sumOver indices (fun k => A i k*B k j)

private def matrixTrace [CommRing K] (indices : List ι) (A : SqMatrix ι K) : K :=
  sumOver indices (fun i => A i i)

private theorem matrixMul_assoc [CommRing K] (indices : List ι) (A B C : SqMatrix ι K) :
    matrixMul indices (matrixMul indices A B) C = matrixMul indices A (matrixMul indices B C) := by
  funext i j
  change sumOver indices (fun l => sumOver indices (fun k => A i k*B k l)*C l j) =
    sumOver indices (fun k => A i k*sumOver indices (fun l => B k l*C l j))
  simp only [← sumOver_mul, ← CommSemiring.mul_comm (sumOver indices _)]
  rw [sumOver_swap]
  congr 1
  funext k
  congr 1
  funext l
  grind

private theorem matrixTrace_mul_comm [CommRing K] (indices : List ι) (A B : SqMatrix ι K) :
    matrixTrace indices (matrixMul indices A B) = matrixTrace indices (matrixMul indices B A) := by
  change sumOver indices (fun i => sumOver indices (fun j => A i j*B j i)) =
    sumOver indices (fun i => sumOver indices (fun j => B i j*A j i))
  rw [sumOver_swap]
  congr 1
  funext i
  congr 1
  funext j
  exact CommSemiring.mul_comm ..

private theorem sumOver_value (indices : List ι) (f : ι → Jet) :
    (sumOver indices f).value = sumOver indices (fun i => (f i).value) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change (f i).value+(sumOver indices f).value = _
    rw [ih]
    rfl

private theorem sumOver_slope (indices : List ι) (f : ι → Jet) :
    (sumOver indices f).slope = sumOver indices (fun i => (f i).slope) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change (f i).slope+(sumOver indices f).slope = _
    rw [ih]
    rfl

private def matrixValue (A : SqMatrix ι Jet) : SqMatrix ι Int := fun i j => (A i j).value
private def matrixSlope (A : SqMatrix ι Jet) : SqMatrix ι Int := fun i j => (A i j).slope

private theorem matrixValue_mul (indices : List ι) (A B : SqMatrix ι Jet) :
    matrixValue (matrixMul indices A B) = matrixMul indices (matrixValue A) (matrixValue B) := by
  funext i j
  exact sumOver_value ..

private def matrixAdd (A B : SqMatrix ι Int) : SqMatrix ι Int := fun i j => A i j+B i j

private theorem matrixSlope_mul (indices : List ι) (A B : SqMatrix ι Jet) :
    matrixSlope (matrixMul indices A B) =
      matrixAdd (matrixMul indices (matrixValue A) (matrixSlope B))
        (matrixMul indices (matrixSlope A) (matrixValue B)) := by
  funext i j
  simp only [matrixSlope, matrixMul, sumOver_slope, jetSlope_mul, sumOver_add, matrixAdd, matrixValue]

private theorem matrixMul_add (indices : List ι) (A B C : SqMatrix ι Int) :
    matrixMul indices A (matrixAdd B C) =
      matrixAdd (matrixMul indices A B) (matrixMul indices A C) := by
  funext i j
  simp [matrixAdd, matrixMul, Int.mul_add, sumOver_add]

private theorem matrixTrace_add (indices : List ι) (A B : SqMatrix ι Int) :
    matrixTrace indices (matrixAdd A B) = matrixTrace indices A + matrixTrace indices B :=
  sumOver_add ..

-- Index zero represents the first power.
private def matrixPositivePower [CommRing K] (indices : List ι) (A : SqMatrix ι K) :
    Nat → SqMatrix ι K
  | 0 => A
  | n+1 => matrixMul indices A (matrixPositivePower indices A n)

private theorem matrixPositivePower_mul [CommRing K] (indices : List ι) (A : SqMatrix ι K)
    (m n : Nat) :
    matrixMul indices (matrixPositivePower indices A m) (matrixPositivePower indices A n) =
      matrixPositivePower indices A (m+n+1) := by
  induction m with
  | zero => simp [Nat.zero_add, matrixPositivePower]
  | succ m ih =>
    change matrixMul indices (matrixMul indices A (matrixPositivePower indices A m))
      (matrixPositivePower indices A n) = _
    rw [matrixMul_assoc, ih, show m+1+n+1 = (m+n+1)+1 by omega]
    rfl

private theorem matrixPositivePower_value (indices : List ι) (A : SqMatrix ι Jet) (n : Nat) :
    matrixValue (matrixPositivePower indices A n) =
      matrixPositivePower indices (matrixValue A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matrixPositivePower, matrixValue_mul, ih, matrixPositivePower]

private theorem weightedTrace_slope_power (indices : List ι) (A : SqMatrix ι Jet) (m n : Nat) :
    matrixTrace indices (matrixMul indices (matrixPositivePower indices (matrixValue A) m)
      (matrixSlope (matrixPositivePower indices A n))) =
      (n+1 : Int) * matrixTrace indices
        (matrixMul indices (matrixPositivePower indices (matrixValue A) (m+n)) (matrixSlope A)) := by
  induction n generalizing m with
  | zero => simp [matrixPositivePower]
  | succ n ih =>
    rw [matrixPositivePower.eq_2 indices A n, matrixSlope_mul, matrixPositivePower_value,
      matrixMul_add, matrixTrace_add, ← matrixMul_assoc]
    have step : matrixMul indices (matrixPositivePower indices (matrixValue A) m) (matrixValue A) =
        matrixPositivePower indices (matrixValue A) (m+1) :=
      matrixPositivePower_mul indices (matrixValue A) m 0
    rw [step, ih (m+1)]
    rw [matrixTrace_mul_comm _ (matrixPositivePower indices (matrixValue A) m)
      (matrixMul indices (matrixSlope A) (matrixPositivePower indices (matrixValue A) n)),
      matrixMul_assoc, matrixPositivePower_mul]
    rw [matrixTrace_mul_comm _ (matrixSlope A),
      show n+m+1 = m+(n+1) by omega, show m+1+n = m+(n+1) by omega]
    simp only [Int.natCast_succ]
    grind

private theorem trace_slope_power (indices : List ι) (A : SqMatrix ι Jet) (n : Nat) :
    (n+1 : Int) ∣ (matrixTrace indices (matrixPositivePower indices A n)).slope := by
  cases n with
  | zero => simp
  | succ n =>
    refine ⟨matrixTrace indices
      (matrixMul indices (matrixPositivePower indices (matrixValue A) n) (matrixSlope A)), ?_⟩
    rw [show (matrixTrace indices (matrixPositivePower indices A (n+1))).slope =
      matrixTrace indices (matrixSlope (matrixPositivePower indices A (n+1))) from sumOver_slope ..]
    rw [matrixPositivePower.eq_2 indices A n, matrixSlope_mul, matrixPositivePower_value, matrixTrace_add]
    change matrixTrace indices (matrixMul indices (matrixPositivePower indices (matrixValue A) 0)
      (matrixSlope (matrixPositivePower indices A n))) + _ = _
    rw [weightedTrace_slope_power, Nat.zero_add,
      matrixTrace_mul_comm _ (matrixSlope A)]
    simp only [Int.natCast_succ]
    grind

open SparseLaurent

private def minusOneSign (n : Int) : Int := if n % 2 = 0 then 1 else -1

private theorem cast_minusOneSign (n : Int) : (minusOneSign n : Rat) = (-1 : Rat)^n := by
  by_cases even : n % 2 = 0
  · have power : (-1 : Rat)^n = 1 := by
      calc
        _ = (-1 : Rat)^(2*(n/2)) := congrArg (fun m : Int => (-1 : Rat)^m) (by omega)
        _ = _ := minusOne_evenExponent _
    simp [minusOneSign, even, power]
  · have power : (-1 : Rat)^n = -1 := by
      calc
        _ = (-1 : Rat)^(2*(n/2)+1) := congrArg (fun m : Int => (-1 : Rat)^m) (by omega)
        _ = _ := by
          rw [Rat.zpow_add (by decide : (-1 : Rat) ≠ 0), minusOne_evenExponent,
            Rat.zpow_one, Rat.one_mul]
    simp [minusOneSign, even, power]

private def monomialJet (e : Int) : Jet := ⟨minusOneSign e, e*minusOneSign (e-1)⟩

private def laurentJet (p : Polynomial) : Jet :=
  sumOver p (fun (e, c) => (Int.cast (R := Jet) c) * monomialJet e)

private theorem laurentJet_value (p : Polynomial) : ((laurentJet p).value : Rat) = evaluate (-1) p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change ((c*minusOneSign e+(laurentJet p).value : Int) : Rat) =
      (c : Rat)*(-1 : Rat)^e+evaluate (-1) p
    rw [Rat.intCast_add, Rat.intCast_mul, cast_minusOneSign, ih]

private theorem laurentJet_slope (p : Polynomial) :
    ((laurentJet p).slope : Rat) = derivativeAtMinusOne p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change ((c*(e*minusOneSign (e-1))+0*minusOneSign e+(laurentJet p).slope : Int) : Rat) =
      ((e*c : Int):Rat)*(-1 : Rat)^(e-1)+derivativeAtMinusOne p
    simp only [Int.zero_mul, Int.add_zero, Rat.intCast_add, Rat.intCast_mul, cast_minusOneSign, ih]
    grind

private theorem laurentJet_shift (p q : Polynomial) (d c : Int) :
    laurentJet (addShift p q d c) = laurentJet p + (Int.cast (R := Jet) c)*monomialJet d*laurentJet q := by
  apply jet_ext
  · apply Rat.intCast_inj.mp
    change ((laurentJet (addShift p q d c)).value : Rat) =
      (((laurentJet p).value + c*minusOneSign d*(laurentJet q).value : Int) : Rat)
    rw [laurentJet_value, evaluate_addShift _ (by decide), Rat.intCast_add, Rat.intCast_mul,
      Rat.intCast_mul, cast_minusOneSign, laurentJet_value, laurentJet_value]
  · apply Rat.intCast_inj.mp
    change ((laurentJet (addShift p q d c)).slope : Rat) =
      (((laurentJet p).slope + (c*minusOneSign d*(laurentJet q).slope +
        (c*(d*minusOneSign (d-1))+0*minusOneSign d)*(laurentJet q).value) : Int) : Rat)
    simp only [Int.zero_mul, Int.add_zero, Rat.intCast_add, Rat.intCast_mul, cast_minusOneSign,
      laurentJet_slope, laurentJet_value]
    rw [derivativeAtMinusOne_addShift, Rat.intCast_mul]
    grind

private theorem trace_jet (w : BraidWord 3) :
    laurentJet (standardTracePolynomial w) = standardBurauTrace (monomialJet 1) (monomialJet (-1)) w ∧
      laurentJet (foldedTracePolynomial w) = foldedBurauTrace (monomialJet 1) (monomialJet (-1)) w :=
  evaluate_tracePolynomials_by laurentJet monomialJet rfl laurentJet_shift rfl rfl w

private def standardBasis : List (Fin 3) := [0, 1, 2]
private def foldedBasis : List Pairing := [.parallel, .nested]

private def standardJetMatrix (w : BraidWord 3) : SqMatrix (Fin 3) Jet :=
  fun i j => burauWord (monomialJet 1) (monomialJet (-1)) w (supported j 1) i

private def foldedJetMatrix (w : BraidWord 3) : SqMatrix Pairing Jet :=
  fun i j => foldedBurauWord (monomialJet 1) (monomialJet (-1)) w (supported j 1) i

private theorem burauWord_linear [CommRing K] (t ti : K) (w : BraidWord 3) (a : K)
    (u v : Column3 K) :
    burauWord t ti w (fun i => a*u i+v i) =
      fun i => a*burauWord t ti w u i+burauWord t ti w v i := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [burauWord, ih]
    funext j
    rcases fin_three j with rfl | rfl | rfl <;> cases c.sign <;>
      simp only [burauGenerator] <;> split <;> simp <;> grind

private theorem foldedBurauWord_linear [CommRing K] (t ti : K) (w : BraidWord 3) (a : K)
    (u v : Column2 K) :
    foldedBurauWord t ti w (fun i => a*u i+v i) =
      fun i => a*foldedBurauWord t ti w u i+foldedBurauWord t ti w v i := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    simp only [foldedBurauWord, ih]
    funext j
    change burauGenerator2 t ti (foldCrossing c)
      (fun i => a*foldedBurauWord t ti w u i+foldedBurauWord t ti w v i) j = _
    generalize foldCrossing c = d
    rcases d with ⟨index, sign⟩
    by_cases h : index.val = 0 <;> cases sign <;> cases j <;> simp [burauGenerator2, h] <;> grind

private theorem standardJetMatrix_append (u v : BraidWord 3) :
    standardJetMatrix (u++v) = matrixMul standardBasis (standardJetMatrix u) (standardJetMatrix v) := by
  let t := monomialJet 1
  let ti := monomialJet (-1)
  have append (u v : BraidWord 3) (a : Column3 Jet) :
      burauWord t ti (u++v) a = burauWord t ti u (burauWord t ti v a) := by
    induction u with
    | nil => rfl
    | cons c u ih => simp only [List.cons_append, burauWord, ih]
  have zero (u : BraidWord 3) : burauWord t ti u (fun _ => 0) = fun _ => 0 := by
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [burauWord, ih]
      funext j
      simp only [burauGenerator]
      split
      · cases c.sign <;> simp <;> grind
      · rfl
  funext i j
  change burauWord t ti (u++v) (supported j 1) i = _
  rw [append]
  let a := burauWord t ti v (supported j 1)
  have basis : a = fun k => a 0*supported 0 1 k+(a 1*supported 1 1 k+(a 2*supported 2 1 k+0)) := by
    funext k
    rcases fin_three k with rfl | rfl | rfl <;> simp [supported] <;> grind
  change burauWord t ti u a i =
    (burauWord t ti u (supported 0 1) i)*a 0+((burauWord t ti u (supported 1 1) i)*a 1+
      ((burauWord t ti u (supported 2 1) i)*a 2+0))
  calc
    _ = burauWord t ti u
        (fun k => a 0*supported 0 1 k+(a 1*supported 1 1 k+(a 2*supported 2 1 k+0))) i :=
      congrArg (fun z => burauWord t ti u z i) basis
    _ = _ := by simp only [burauWord_linear, zero]; grind

private theorem foldedJetMatrix_append (u v : BraidWord 3) :
    foldedJetMatrix (u++v) = matrixMul foldedBasis (foldedJetMatrix u) (foldedJetMatrix v) := by
  let t := monomialJet 1
  let ti := monomialJet (-1)
  have append (u v : BraidWord 3) (a : Column2 Jet) :
      foldedBurauWord t ti (u++v) a = foldedBurauWord t ti u (foldedBurauWord t ti v a) := by
    induction u with
    | nil => rfl
    | cons c u ih => simp only [List.cons_append, foldedBurauWord, ih]
  have zero (u : BraidWord 3) : foldedBurauWord t ti u (fun _ => 0) = fun _ => 0 := by
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [foldedBurauWord, ih]
      funext j
      rcases foldCrossing c with ⟨index, sign⟩
      by_cases h : index.val = 0 <;> cases sign <;> cases j <;> simp [burauGenerator2, h] <;> grind
  funext i j
  change foldedBurauWord t ti (u++v) (supported j 1) i = _
  rw [append]
  let a := foldedBurauWord t ti v (supported j 1)
  have basis : a = fun k =>
      a .parallel*supported .parallel 1 k+(a .nested*supported .nested 1 k+0) := by
    funext k
    cases k <;> simp [supported] <;> grind
  change foldedBurauWord t ti u a i =
    (foldedBurauWord t ti u (supported .parallel 1) i)*a .parallel+
      ((foldedBurauWord t ti u (supported .nested 1) i)*a .nested+0)
  calc
    _ = foldedBurauWord t ti u
        (fun k => a .parallel*supported .parallel 1 k+(a .nested*supported .nested 1 k+0)) i :=
      congrArg (fun z => foldedBurauWord t ti u z i) basis
    _ = _ := by simp only [foldedBurauWord_linear, zero]; grind

private theorem standardJetMatrix_replicate (w : BraidWord 3) (n : Nat) :
    standardJetMatrix ((List.replicate (n+1) w).flatten) =
      matrixPositivePower standardBasis (standardJetMatrix w) n := by
  induction n with
  | zero => simp [matrixPositivePower]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, standardJetMatrix_append, ih, matrixPositivePower]

private theorem foldedJetMatrix_replicate (w : BraidWord 3) (n : Nat) :
    foldedJetMatrix ((List.replicate (n+1) w).flatten) =
      matrixPositivePower foldedBasis (foldedJetMatrix w) n := by
  induction n with
  | zero => simp [matrixPositivePower]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, foldedJetMatrix_append, ih, matrixPositivePower]

private theorem standardJetMatrix_trace (w : BraidWord 3) :
    matrixTrace standardBasis (standardJetMatrix w) = laurentJet (standardTracePolynomial w) := by
  rw [(trace_jet w).1]
  simp only [matrixTrace, standardBasis, sumOver, List.foldr_cons, List.foldr_nil,
    standardJetMatrix, standardBurauTrace]
  grind

private theorem foldedJetMatrix_trace (w : BraidWord 3) :
    matrixTrace foldedBasis (foldedJetMatrix w) = laurentJet (foldedTracePolynomial w) := by
  rw [(trace_jet w).2]
  simp only [matrixTrace, foldedBasis, sumOver, List.foldr_cons, List.foldr_nil,
    foldedJetMatrix, foldedBurauTrace]
  grind

/-- At the Burau parameter minus one, each of the two trace derivatives
of an (n+1)-fold repeated four-braid word is an integer multiple of (n+1). -/
theorem traceDerivativesAtMinusOne_multiple_of_power (w : BraidWord 3) (n : Nat) :
    ∃ a b : Int,
      burauTraceDerivativesAtMinusOne ((List.replicate (n+1) w).flatten) =
        ((((n+1 : Int)*a : Int) : Rat), (((n+1 : Int)*b : Int) : Rat)) := by
  let power := (List.replicate (n+1) w).flatten
  have standard := trace_slope_power standardBasis (standardJetMatrix w) n
  have folded := trace_slope_power foldedBasis (foldedJetMatrix w) n
  rw [← standardJetMatrix_replicate, standardJetMatrix_trace] at standard
  rw [← foldedJetMatrix_replicate, foldedJetMatrix_trace] at folded
  obtain ⟨a, ha⟩ := standard
  obtain ⟨b, hb⟩ := folded
  refine ⟨a, b, ?_⟩
  change (derivativeAtMinusOne (standardTracePolynomial power),
    derivativeAtMinusOne (foldedTracePolynomial power)) = _
  rw [← laurentJet_slope, ← laurentJet_slope, ha, hb]

/-- A four-strand knot closure of a proper power has nonunit Jones
polynomial. This restricts the power word without assumptions on the seed. -/
theorem not_unitJones_of_proper_power (w : BraidWord 3) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3, (List.replicate n w).flatten⟩) :
    jonesCoefficient ⟨3, (List.replicate n w).flatten⟩ ≠ oneCoefficient := by
  cases n with
  | zero => omega
  | succ n =>
    intro unit
    let power := (List.replicate (n+1) w).flatten
    have necessary := unitJones_traceDerivativesAtMinusOne power knot unit
    obtain ⟨a, b, divisible⟩ := traceDerivativesAtMinusOne_multiple_of_power w n
    change burauTraceDerivativesAtMinusOne power = _ at divisible
    rw [divisible] at necessary
    rw [← cast_minusOneSign, ← Rat.intCast_sub] at necessary
    have eq := Rat.intCast_inj.mp necessary
    change (n+1 : Int)*b-(n+1 : Int)*a =
      minusOneSign (-((writhe power+1)/2)) at eq
    rw [← Int.mul_sub] at eq
    have dvd : (n+1 : Int) ∣ minusOneSign (-((writhe power+1)/2)) :=
      ⟨b-a, eq.symm⟩
    unfold minusOneSign at dvd
    split at dvd
    · have h := Int.le_of_dvd (by decide : (0 : Int) < 1) dvd
      omega
    · have h := Int.le_of_dvd (by decide : (0 : Int) < 1) (Int.dvd_neg.mp dvd)
      omega

/-- A knot with unit Jones polynomial has no four-strand representative
that is a proper power, even after changing representatives by Markov moves. -/
theorem not_markov_proper_power_of_unitJones {b : Braid} (knot : IsKnot b)
    (unit : jonesCoefficient b = oneCoefficient) (w : BraidWord 3) (n : Nat) (proper : 1 < n) :
    ¬ MarkovEquivalent b ⟨3, (List.replicate n w).flatten⟩ := by
  intro move
  have knotPower := SingletonCut.isKnot_of_markov move knot
  have unitPower := (jonesCoefficient_markov move).symm.trans unit
  exact not_unitJones_of_proper_power w n proper knotPower unitPower

private def positiveFullTwistWord : BraidWord 3 := addPositiveFullTwists 1 []

private def oneMatrix [DecidableEq ι] (q : Jet) : SqMatrix ι Jet :=
  fun i j => if i = j then q else 0

private theorem standardJet_fullTwist :
    standardJetMatrix positiveFullTwistWord = oneMatrix ⟨1, -4⟩ := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem standardJet_inverseFullTwist :
    standardJetMatrix (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix ⟨1, 4⟩ := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem foldedJet_fullTwist :
    foldedJetMatrix positiveFullTwistWord = oneMatrix ⟨1, -6⟩ := by
  funext i j
  cases i <;> cases j <;> decide +kernel

private theorem foldedJet_inverseFullTwist :
    foldedJetMatrix (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix ⟨1, 6⟩ := by
  funext i j
  cases i <;> cases j <;> decide +kernel

private theorem standardJet_mul_oneMatrix (q : Jet) (A : SqMatrix (Fin 3) Jet) :
    matrixMul standardBasis (oneMatrix q) A = fun i j => q * A i j := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;>
    simp [matrixMul, standardBasis, oneMatrix, sumOver] <;> grind

private theorem foldedJet_mul_oneMatrix (q : Jet) (A : SqMatrix Pairing Jet) :
    matrixMul foldedBasis (oneMatrix q) A = fun i j => q * A i j := by
  funext i j
  cases i <;> simp [matrixMul, foldedBasis, oneMatrix, sumOver] <;> grind

private theorem trace_scale [CommRing K] (indices : List ι) (q : K) (A : SqMatrix ι K) :
    matrixTrace indices (fun i j => q*A i j) = q*matrixTrace indices A := by
  unfold matrixTrace
  simp only [CommSemiring.mul_comm q, sumOver_mul]

private abbrev standardJetTrace (w : BraidWord 3) : Jet := matrixTrace standardBasis (standardJetMatrix w)
private abbrev foldedJetTrace (w : BraidWord 3) : Jet := matrixTrace foldedBasis (foldedJetMatrix w)

private theorem trace_signedFullTwists (trace : BraidWord 3 → Jet) (d : Int)
    (positive : ∀ w, trace (positiveFullTwistWord ++ w) = ⟨1, -d⟩*trace w)
    (negative : ∀ w, trace (ArtinWord.inverseWord positiveFullTwistWord ++ w) = ⟨1, d⟩*trace w)
    (w : BraidWord 3) (m : Int) :
    trace (addSignedFullTwists m w) = ⟨1, -d*m⟩*trace w := by
  cases m with
  | ofNat m =>
    induction m with
    | zero =>
      change trace w = (⟨1, -d*0⟩ : Jet)*trace w
      rw [Int.mul_zero]
      exact (Semiring.one_mul _).symm
    | succ m ih =>
      change trace (positiveFullTwistWord ++ addPositiveFullTwists m w) = _
      rw [positive, show addPositiveFullTwists m w = addSignedFullTwists (Int.ofNat m) w by rfl,
        ih, ← Semiring.mul_assoc]
      congr 1
      apply jet_ext
      · rfl
      · change 1*(-d*(m : Int)) + (-d)*1 = -d*((m+1 : Nat) : Int)
        rw [Int.natCast_succ]
        grind
  | negSucc m =>
    induction m with
    | zero =>
      change trace (ArtinWord.inverseWord positiveFullTwistWord ++ w) = _
      rw [negative]
      congr 1
      apply jet_ext
      · rfl
      · change d = -d*(-1)
        grind
    | succ m ih =>
      change trace (ArtinWord.inverseWord positiveFullTwistWord ++
        addSignedFullTwists (Int.negSucc m) w) = _
      rw [negative, ih, ← Semiring.mul_assoc]
      congr 1
      apply jet_ext
      · rfl
      · change 1*(-d*Int.negSucc m)+d*1 = -d*Int.negSucc (m+1)
        rw [show Int.negSucc (m+1) = Int.negSucc m - 1 by omega]
        grind

private theorem standardJetTrace_signedTwist (w : BraidWord 3) (m : Int) :
    standardJetTrace (addSignedFullTwists m w) = ⟨1, -4*m⟩ * standardJetTrace w := by
  apply trace_signedFullTwists
  · intro w
    unfold standardJetTrace
    rw [standardJetMatrix_append, standardJet_fullTwist, standardJet_mul_oneMatrix, trace_scale]
  · intro w
    unfold standardJetTrace
    rw [standardJetMatrix_append, standardJet_inverseFullTwist, standardJet_mul_oneMatrix, trace_scale]

private theorem foldedJetTrace_signedTwist (w : BraidWord 3) (m : Int) :
    foldedJetTrace (addSignedFullTwists m w) = ⟨1, -6*m⟩ * foldedJetTrace w := by
  apply trace_signedFullTwists
  · intro w
    unfold foldedJetTrace
    rw [foldedJetMatrix_append, foldedJet_fullTwist, foldedJet_mul_oneMatrix, trace_scale]
  · intro w
    unfold foldedJetTrace
    rw [foldedJetMatrix_append, foldedJet_inverseFullTwist, foldedJet_mul_oneMatrix, trace_scale]

/-- The integral folded Burau trace at the parameter minus one. -/
def foldedTraceAtMinusOneInt (w : BraidWord 3) : Int := (foldedJetTrace w).value

theorem cast_foldedTraceAtMinusOneInt (w : BraidWord 3) :
    (foldedTraceAtMinusOneInt w : Rat) = foldedBurauTrace (-1 : Rat) (-1) w := by
  unfold foldedTraceAtMinusOneInt foldedJetTrace
  rw [foldedJetMatrix_trace, laurentJet_value, evaluate_foldedTracePolynomial _ (by decide),
    show (-1 : Rat)⁻¹ = -1 by decide +kernel]

private theorem standardJetTrace_value (w : BraidWord 3) :
    (standardJetTrace w).value = 1 + foldedTraceAtMinusOneInt w := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_add, Rat.intCast_one, cast_foldedTraceAtMinusOneInt]
  unfold standardJetTrace
  rw [standardJetMatrix_trace, laurentJet_value, evaluate_standardTracePolynomial _ (by decide),
    show (-1 : Rat)⁻¹ = -1 by decide +kernel, standardBurauTrace_minusOne]

private def traceSlopeDifference (w : BraidWord 3) : Int :=
  (foldedJetTrace w).slope - (standardJetTrace w).slope

private theorem cast_traceSlopeDifference (w : BraidWord 3) :
    (traceSlopeDifference w : Rat) =
      (burauTraceDerivativesAtMinusOne w).2 - (burauTraceDerivativesAtMinusOne w).1 := by
  unfold traceSlopeDifference foldedJetTrace standardJetTrace
  rw [Rat.intCast_sub, foldedJetMatrix_trace, standardJetMatrix_trace, laurentJet_slope, laurentJet_slope]
  rfl

private theorem traceSlopeDifference_signedTwist (m : Int) (w : BraidWord 3) :
    traceSlopeDifference (addSignedFullTwists m w) =
      traceSlopeDifference w + 2*m*(2-foldedTraceAtMinusOneInt w) := by
  unfold traceSlopeDifference
  rw [foldedJetTrace_signedTwist, standardJetTrace_signedTwist, jetSlope_mul, jetSlope_mul]
  change 1*(foldedJetTrace w).slope+(-6*m)*foldedTraceAtMinusOneInt w -
      (1*(standardJetTrace w).slope+(-4*m)*(standardJetTrace w).value) = _
  rw [standardJetTrace_value]
  grind

private theorem writhe_append (u v : BraidWord 3) : writhe (u++v) = writhe u + writhe v := by
  simp [writhe, List.map_append, List.sum_append]

private theorem writhe_signedFullTwist (m : Int) (w : BraidWord 3) :
    writhe (addSignedFullTwists m w) = writhe w+12*m := by
  cases m with
  | ofNat m => exact writhe_addPositiveFullTwists m w
  | negSucc m =>
    have inverseWrithe : writhe (ArtinWord.inverseWord positiveFullTwistWord) = -12 := by decide +kernel
    induction m with
    | zero =>
      change writhe (ArtinWord.inverseWord positiveFullTwistWord ++ w) = _
      rw [writhe_append, inverseWrithe]
      omega
    | succ m ih =>
      change writhe (ArtinWord.inverseWord positiveFullTwistWord ++
        addSignedFullTwists (Int.negSucc m) w) = _
      rw [writhe_append, inverseWrithe, ih]
      omega

/-- At the integral value of the folded trace, a unit-Jones knot that is a
twisted power satisfies a congruence modulo its power exponent. -/
theorem unitJones_signedFullTwist_power_congruence (w : BraidWord 3) (m : Int)
    (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    (n : Int) ∣ sign - 2*m*(2-foldedTraceAtMinusOneInt power) := by
  cases n with
  | zero => omega
  | succ n =>
    let power := (List.replicate (n+1) w).flatten
    let twist := addSignedFullTwists m power
    let sign := minusOneSign (-((writhe power+1)/2))
    have necessary := unitJones_traceDerivativesAtMinusOne twist knot unit
    rw [← cast_traceSlopeDifference, ← cast_minusOneSign] at necessary
    have invariant : minusOneSign (-((writhe twist+1)/2)) = sign := by
      change minusOneSign (-((writhe (addSignedFullTwists m power)+1)/2)) =
        minusOneSign (-((writhe power+1)/2))
      rw [writhe_signedFullTwist]
      unfold minusOneSign
      rw [show (-((writhe power+12*m+1)/2)) % 2 = (-((writhe power+1)/2)) % 2 by omega]
    have slope : traceSlopeDifference twist = sign := (Rat.intCast_inj.mp necessary).trans invariant
    have shifted := traceSlopeDifference_signedTwist m power
    have factor : (n+1 : Int) ∣ traceSlopeDifference power := by
      have standard := trace_slope_power standardBasis (standardJetMatrix w) n
      have folded := trace_slope_power foldedBasis (foldedJetMatrix w) n
      rw [← standardJetMatrix_replicate] at standard
      rw [← foldedJetMatrix_replicate] at folded
      exact Int.dvd_sub folded standard
    have eq : sign - 2*m*(2-foldedTraceAtMinusOneInt power) = traceSlopeDifference power := by
      change traceSlopeDifference twist = _ at shifted
      omega
    change ((n+1 : Nat) : Int) ∣ sign - 2*m*(2-foldedTraceAtMinusOneInt power)
    rw [eq, Int.natCast_succ]
    exact factor

/-- The power exponent and the full-twist correction must be coprime for
a four-strand twisted power with knot closure and unit Jones polynomial. -/
theorem unitJones_signedFullTwist_power_gcd_eq_one (w : BraidWord 3) (m : Int)
    (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩ = oneCoefficient) :
    Int.gcd (n : Int) (2*m*(2-foldedTraceAtMinusOneInt ((List.replicate n w).flatten))) = 1 := by
  let correction := 2*m*(2-foldedTraceAtMinusOneInt ((List.replicate n w).flatten))
  let common := Int.gcd (n : Int) correction
  let sign := minusOneSign (-((writhe ((List.replicate n w).flatten)+1)/2))
  have cong : (n : Int) ∣ sign - correction :=
    unitJones_signedFullTwist_power_congruence w m n positive knot unit
  have signUnit : sign = 1 ∨ sign = -1 := by
    unfold sign minusOneSign
    split <;> simp
  have dvdDifference : (common : Int) ∣ sign - correction :=
    Int.dvd_trans (Int.gcd_dvd_left _ _) cong
  have dvdSum := Int.dvd_add dvdDifference (Int.gcd_dvd_right (n : Int) correction)
  have dvdSign : (common : Int) ∣ sign := by simpa only [Int.sub_add_cancel] using dvdSum
  have dvdOne : (common : Int) ∣ 1 := by
    rcases signUnit with h | h
    · simpa only [h] using dvdSign
    · rw [h] at dvdSign
      exact Int.dvd_neg.mp dvdSign
  exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd.mp dvdOne)

private def foldedDet (A : SqMatrix Pairing Int) : Int :=
  A .parallel .parallel*A .nested .nested - A .parallel .nested*A .nested .parallel

private theorem foldedDet_mul (A B : SqMatrix Pairing Int) :
    foldedDet (matrixMul foldedBasis A B) = foldedDet A * foldedDet B := by
  simp only [foldedDet, matrixMul, foldedBasis, sumOver, List.foldr_cons, List.foldr_nil]
  grind

private theorem foldedDet_word (w : BraidWord 3) : foldedDet (matrixValue (foldedJetMatrix w)) = 1 := by
  induction w with
  | nil => decide +kernel
  | cons c w ih =>
    change foldedDet (matrixValue (foldedJetMatrix ([c]++w))) = _
    rw [foldedJetMatrix_append, matrixValue_mul, foldedDet_mul, ih, Int.mul_one]
    obtain ⟨i, sign⟩ := c
    rcases fin_three i with rfl | rfl | rfl <;> cases sign <;> decide +kernel

private theorem foldedTrace_square (A : SqMatrix Pairing Int) (detOne : foldedDet A = 1) :
    matrixTrace foldedBasis (matrixMul foldedBasis A A) =
      (matrixTrace foldedBasis A)^2 - 2 := by
  unfold foldedDet at detOne
  simp only [matrixTrace, matrixMul, foldedBasis, sumOver, List.foldr_cons, List.foldr_nil]
  grind

private theorem foldedTrace_cayleyHamilton (A C : SqMatrix Pairing Int) (detOne : foldedDet A = 1) :
    matrixTrace foldedBasis (matrixMul foldedBasis A (matrixMul foldedBasis A C)) =
      matrixTrace foldedBasis A * matrixTrace foldedBasis (matrixMul foldedBasis A C) -
        matrixTrace foldedBasis C := by
  unfold foldedDet at detOne
  simp only [matrixTrace, matrixMul, foldedBasis, sumOver, List.foldr_cons, List.foldr_nil]
  grind

private theorem foldedTraceAtMinusOneInt_power (w : BraidWord 3) (n : Nat) :
    foldedTraceAtMinusOneInt ((List.replicate (n+1) w).flatten) =
      matrixTrace foldedBasis (matrixPositivePower foldedBasis (matrixValue (foldedJetMatrix w)) n) := by
  unfold foldedTraceAtMinusOneInt foldedJetTrace
  rw [foldedJetMatrix_replicate]
  change (matrixTrace foldedBasis (matrixPositivePower foldedBasis (foldedJetMatrix w) n)).value =
    matrixTrace foldedBasis (matrixPositivePower foldedBasis (matrixValue (foldedJetMatrix w)) n)
  rw [← matrixPositivePower_value]
  exact sumOver_value ..

/-- A folded trace congruent to two at minus one stays congruent to two
after taking a positive power. -/
theorem dvd_foldedTraceAtMinusOneInt_power_sub_two (w : BraidWord 3) (d : Int)
    (traceTwo : d ∣ foldedTraceAtMinusOneInt w - 2) (n : Nat) (positive : 0 < n) :
    d ∣ foldedTraceAtMinusOneInt ((List.replicate n w).flatten) - 2 := by
  cases n with
  | zero => omega
  | succ n =>
    let A := matrixValue (foldedJetMatrix w)
    let T := fun j => matrixTrace foldedBasis (matrixPositivePower foldedBasis A j)
    have T0 : T 0 = foldedTraceAtMinusOneInt w := (sumOver_value ..).symm
    have T1 : T 1 = (T 0)^2-2 := foldedTrace_square A (foldedDet_word w)
    have recur (j : Nat) : T (j+2) = T 0 * T (j+1) - T j :=
      foldedTrace_cayleyHamilton A (matrixPositivePower foldedBasis A j) (foldedDet_word w)
    have base := T0 ▸ traceTwo
    have all (j : Nat) : d ∣ T j - 2 ∧ d ∣ T (j+1) - 2 := by
      induction j with
      | zero =>
        refine ⟨base, ?_⟩
        rw [T1, show T 0 ^ 2 - 2 - 2 = (T 0-2)*(T 0+2) by grind]
        exact Int.dvd_trans base (Int.dvd_mul_right _ _)
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        rw [recur, show T 0*T (j+1)-T j-2 =
          (T 0-2)*T (j+1) + 2*(T (j+1)-2) - (T j-2) by grind]
        exact Int.dvd_sub (Int.dvd_add (Int.dvd_trans base (Int.dvd_mul_right _ _))
          (Int.dvd_trans ih.2 (Int.dvd_mul_left _ _))) ih.1
    rw [foldedTraceAtMinusOneInt_power]
    exact (all n).1

/-- A common nontrivial divisor of the power exponent and the seed's
folded trace minus two excludes every signed full twist of that power. -/
theorem not_unitJones_of_signedFullTwist_power_of_trace_divisor (w : BraidWord 3)
    (m : Int) (n : Nat) (positive : 0 < n) (d : Int) (nontrivial : 1 < d)
    (dividesPower : d ∣ (n : Int)) (dividesTrace : d ∣ foldedTraceAtMinusOneInt w - 2)
    (knot : IsKnot ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩) :
    jonesCoefficient ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩ ≠ oneCoefficient := by
  intro unit
  let power := (List.replicate n w).flatten
  have trace := dvd_foldedTraceAtMinusOneInt_power_sub_two w d dividesTrace n positive
  have reverse : d ∣ 2-foldedTraceAtMinusOneInt power := by
    rw [show 2-foldedTraceAtMinusOneInt power = -(foldedTraceAtMinusOneInt power - 2) by omega]
    exact Int.dvd_neg.mpr trace
  have gcd := unitJones_signedFullTwist_power_gcd_eq_one w m n positive knot unit
  have correction := Int.dvd_trans reverse (Int.dvd_mul_left (2*m) (2-foldedTraceAtMinusOneInt power))
  have impossible := Int.dvd_coe_gcd dividesPower correction
  change d ∣ (Int.gcd (n : Int) (2*m*(2-foldedTraceAtMinusOneInt power)) : Int) at impossible
  rw [gcd] at impossible
  have bound := Int.le_of_dvd (by decide : (0 : Int) < 1) impossible
  omega

/-- If the seed's folded trace is two at minus one, no signed full twist
of any proper power can have both knot closure and unit Jones polynomial. -/
theorem not_unitJones_of_signedFullTwist_power_of_foldedTrace_two (w : BraidWord 3)
    (traceTwo : foldedTraceAtMinusOneInt w = 2) (m : Int) (n : Nat) (proper : 1 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩) :
    jonesCoefficient ⟨3, addSignedFullTwists m ((List.replicate n w).flatten)⟩ ≠ oneCoefficient := by
  apply not_unitJones_of_signedFullTwist_power_of_trace_divisor w m n (by omega) (n : Int)
    (by omega) (Int.dvd_refl _) _ knot
  rw [traceTwo, Int.sub_self]
  exact ⟨0, by simp⟩

/-- A rotation word with the last crossing reversed. -/
def mixedRotationWord : BraidWord 3 := [⟨0,.positive⟩, ⟨1,.positive⟩, ⟨2,.negative⟩]

private theorem mixedRotationWord_foldedTrace :
    foldedTraceAtMinusOneInt mixedRotationWord = 2 := by decide +kernel

private theorem mixedRotationWord_follow (x : Nat) :
    ClosurePermutation.follow (mixedRotationWord.map Crossing.index) x =
      if x < 4 then (x+3)%4 else x := by
  by_cases small : x < 4
  · have cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel
  · have n0 : x ≠ 0 := by omega
    have n1 : x ≠ 1 := by omega
    have n2 : x ≠ 2 := by omega
    have n3 : x ≠ 3 := by omega
    simp [ClosurePermutation.follow, ClosurePermutation.swap, mixedRotationWord, small, n0, n1, n2, n3]

private theorem mixedRotationWord_power_follow (n x : Nat) :
    ClosurePermutation.follow (((List.replicate n mixedRotationWord).flatten).map Crossing.index) x =
      if x < 4 then (x+3*n)%4 else x := by
  induction n generalizing x with
  | zero =>
    change x = if x < 4 then (x+3*0)%4 else x
    split <;> omega
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append]
    rw [show ∀ u v : List (Fin 3), ClosurePermutation.follow (u++v) x =
      ClosurePermutation.follow v (ClosurePermutation.follow u x) from fun _ _ => List.foldl_append]
    rw [ih, mixedRotationWord_follow]
    by_cases small : x < 4
    · have bounded : (x+3)%4 < 4 := Nat.mod_lt _ (by decide)
      rw [ite_eq_left small, ite_eq_left bounded, ite_eq_left small]
      omega
    · rw [ite_eq_right small, ite_eq_right small, ite_eq_right small]

private theorem mixedRotationWord_power_isKnot (n : Nat) (odd : n % 2 = 1) :
    IsKnot ⟨3, (List.replicate n mixedRotationWord).flatten⟩ := by
  have same (x : Nat) :
      ClosurePermutation.follow (((List.replicate n mixedRotationWord).flatten).map Crossing.index) x =
        ClosurePermutation.follow (((List.replicate (n%4) mixedRotationWord).flatten).map Crossing.index) x := by
    rw [mixedRotationWord_power_follow, mixedRotationWord_power_follow]
    split <;> omega
  have small : n % 4 = 1 ∨ n % 4 = 3 := by omega
  unfold IsKnot
  rw [ClosurePermutation.componentCount_eq_cycleCount, ClosurePermutation.cycleCount_eq_of_follow_eq same]
  change ClosurePermutation.cycleCount (((List.replicate (n%4) mixedRotationWord).flatten).map Crossing.index) = 1
  rcases small with small | small <;> rw [small] <;> decide +kernel

/-- Every signed full twist of an odd proper power of the mixed rotation
closes to a knot with nonunit Jones polynomial. -/
theorem mixedRotationPower_signedFullTwist_nonunit (m : Int) (n : Nat)
    (odd : n % 2 = 1) (proper : 1 < n) :
    let b : Braid := ⟨3, addSignedFullTwists m ((List.replicate n mixedRotationWord).flatten)⟩
    IsKnot b ∧ jonesCoefficient b ≠ oneCoefficient := by
  have knot := (addSignedFullTwists_isKnot_iff m _).mpr (mixedRotationWord_power_isKnot n odd)
  exact ⟨knot, not_unitJones_of_signedFullTwist_power_of_foldedTrace_two
    mixedRotationWord mixedRotationWord_foldedTrace m n proper knot⟩

end Jones.TL₄
