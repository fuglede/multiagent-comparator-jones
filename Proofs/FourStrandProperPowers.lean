import Proofs.FourStrandUnitConstraints
import Proofs.FourStrandSignedTwists
import Proofs.SingletonWidthReduction
import Proofs.LaurentTraceDerivatives
import Proofs.FifthLaurentTrace

/-!
# Proper powers of four-strand braids

First jets retain a Laurent polynomial's value and derivative. Cyclicity
of matrix trace makes the derivative on an `n`-fold concatenation an
integer multiple of `n`. The two Burau traces at minus one give the
proper-power exclusion and a congruence for signed full twists.

Nested first jets retain second derivatives at one and at minus one.
These give further divisibility constraints on the signed full-twist
index and on the folded trace of the untwisted power.
-/

namespace Jones.TL₄

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

attribute [local instance] Lean.Grind.Semiring.natCast

private structure FirstJet (K : Type) where
  value : K
  slope : K
  deriving DecidableEq

private abbrev Jet := FirstJet Int
private abbrev SecondJet := FirstJet Jet

private def jetPow [CommRing K] (a : FirstJet K) : Nat → FirstJet K
  | 0 => ⟨1, 0⟩
  | n+1 =>
    let b := jetPow a n
    ⟨b.value * a.value, b.value * a.slope + b.slope * a.value⟩

private theorem jet_ext {a b : FirstJet K} (value : a.value = b.value) (slope : a.slope = b.slope) :
    a = b := by cases a; cases b; congr

private instance [CommRing K] : CommRing (FirstJet K) where
  add a b := ⟨a.value + b.value, a.slope + b.slope⟩
  mul a b := ⟨a.value * b.value, a.value * b.slope + a.slope * b.value⟩
  neg a := ⟨-a.value, -a.slope⟩
  sub a b := ⟨a.value - b.value, a.slope - b.slope⟩
  natCast := ⟨fun n => ⟨n, 0⟩⟩
  ofNat := fun n => ⟨⟨OfNat.ofNat (α := K) n, 0⟩⟩
  intCast := ⟨fun n => ⟨Int.cast n, 0⟩⟩
  nsmul := ⟨fun n a => ⟨n * a.value, n * a.slope⟩⟩
  zsmul := ⟨fun n a => ⟨Int.cast n * a.value, Int.cast n * a.slope⟩⟩
  npow := ⟨jetPow⟩
  add_zero a := jet_ext (Semiring.add_zero _) (Semiring.add_zero _)
  add_comm a b := jet_ext (Semiring.add_comm ..) (Semiring.add_comm ..)
  add_assoc a b c := jet_ext (Semiring.add_assoc ..) (Semiring.add_assoc ..)
  mul_assoc a b c := by
    apply jet_ext (Semiring.mul_assoc ..)
    change a.value*b.value*c.slope+(a.value*b.slope+a.slope*b.value)*c.value =
      a.value*(b.value*c.slope+b.slope*c.value)+a.slope*(b.value*c.value)
    grind
  mul_one a := jet_ext (Semiring.mul_one _) (by
    change a.value*0+a.slope*1 = a.slope
    grind)
  one_mul a := jet_ext (Semiring.one_mul _) (by
    change 1*a.slope+0*a.value = a.slope
    grind)
  left_distrib a b c := by
    apply jet_ext (Semiring.left_distrib ..)
    change a.value*(b.slope+c.slope)+a.slope*(b.value+c.value) =
      a.value*b.slope+a.slope*b.value+(a.value*c.slope+a.slope*c.value)
    grind
  right_distrib a b c := by
    apply jet_ext (Semiring.right_distrib ..)
    change (a.value+b.value)*c.slope+(a.slope+b.slope)*c.value =
      a.value*c.slope+a.slope*c.value+(b.value*c.slope+b.slope*c.value)
    grind
  zero_mul a := jet_ext (Semiring.zero_mul _) (by
    change 0*a.slope+0*a.value = 0
    grind)
  mul_zero a := jet_ext (Semiring.mul_zero _) (by
    change a.value*0+a.slope*0 = 0
    grind)
  pow_zero a := rfl
  pow_succ a n := rfl
  ofNat_succ n := jet_ext (Semiring.ofNat_succ _) (Semiring.add_zero _).symm
  ofNat_eq_natCast n := jet_ext (Semiring.ofNat_eq_natCast _) rfl
  nsmul_eq_natCast_mul n a := jet_ext rfl (by change (n : K)*a.slope = n*a.slope+0*a.value; grind)
  neg_add_cancel a := jet_ext (Ring.neg_add_cancel _) (Ring.neg_add_cancel _)
  sub_eq_add_neg a b := jet_ext (Ring.sub_eq_add_neg ..) (Ring.sub_eq_add_neg ..)
  neg_zsmul n a := by
    apply jet_ext
    · change (Int.cast (-n) : K)*a.value = -((Int.cast n : K)*a.value)
      rw [Ring.intCast_neg]
      grind
    · change (Int.cast (-n) : K)*a.slope = -((Int.cast n : K)*a.slope)
      rw [Ring.intCast_neg]
      grind
  zsmul_natCast_eq_nsmul n a := by
    apply jet_ext
    · change (Int.cast (n : Int) : K)*a.value = (n : K)*a.value
      rw [Ring.intCast_natCast]
    · change (Int.cast (n : Int) : K)*a.slope = (n : K)*a.slope
      rw [Ring.intCast_natCast]
  intCast_ofNat n := jet_ext (Ring.intCast_ofNat _) rfl
  intCast_neg n := jet_ext (Ring.intCast_neg _) (by change (0 : K) = -0; grind)
  mul_comm a b := by
    apply jet_ext (CommSemiring.mul_comm ..)
    change a.value*b.slope+a.slope*b.value = b.value*a.slope+b.slope*a.value
    grind

private theorem jetSlope_mul [CommRing K] (a b : FirstJet K) :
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

private theorem sumOver_value [CommRing K] (indices : List ι) (f : ι → FirstJet K) :
    (sumOver indices f).value = sumOver indices (fun i => (f i).value) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change (f i).value+(sumOver indices f).value = _
    rw [ih]
    rfl

private theorem sumOver_slope [CommRing K] (indices : List ι) (f : ι → FirstJet K) :
    (sumOver indices f).slope = sumOver indices (fun i => (f i).slope) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    change (f i).slope+(sumOver indices f).slope = _
    rw [ih]
    rfl

private def matrixValue [CommRing K] (A : SqMatrix ι (FirstJet K)) : SqMatrix ι K := fun i j => (A i j).value
private def matrixSlope [CommRing K] (A : SqMatrix ι (FirstJet K)) : SqMatrix ι K := fun i j => (A i j).slope

private theorem matrixValue_mul [CommRing K] (indices : List ι) (A B : SqMatrix ι (FirstJet K)) :
    matrixValue (matrixMul indices A B) = matrixMul indices (matrixValue A) (matrixValue B) := by
  funext i j
  exact sumOver_value indices (fun k => A i k*B k j)

private def matrixAdd [CommRing K] (A B : SqMatrix ι K) : SqMatrix ι K := fun i j => A i j+B i j

private theorem matrixSlope_mul [CommRing K] (indices : List ι) (A B : SqMatrix ι (FirstJet K)) :
    matrixSlope (matrixMul indices A B) =
      matrixAdd (matrixMul indices (matrixValue A) (matrixSlope B))
        (matrixMul indices (matrixSlope A) (matrixValue B)) := by
  funext i j
  simp only [matrixSlope, matrixMul, sumOver_slope, jetSlope_mul, sumOver_add, matrixAdd, matrixValue]

private theorem matrixMul_add [CommRing K] (indices : List ι) (A B C : SqMatrix ι K) :
    matrixMul indices A (matrixAdd B C) =
      matrixAdd (matrixMul indices A B) (matrixMul indices A C) := by
  funext i j
  simp [matrixAdd, matrixMul, Semiring.left_distrib, sumOver_add]

private theorem matrixTrace_add [CommRing K] (indices : List ι) (A B : SqMatrix ι K) :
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

private theorem matrixPositivePower_value [CommRing K] (indices : List ι) (A : SqMatrix ι (FirstJet K)) (n : Nat) :
    matrixValue (matrixPositivePower indices A n) =
      matrixPositivePower indices (matrixValue A) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [matrixPositivePower, matrixValue_mul, ih, matrixPositivePower]

private theorem weightedTrace_slope_power [CommRing K] (indices : List ι) (A : SqMatrix ι (FirstJet K)) (m n : Nat) :
    matrixTrace indices (matrixMul indices (matrixPositivePower indices (matrixValue A) m)
      (matrixSlope (matrixPositivePower indices A n))) =
      ((n : K)+1) * matrixTrace indices
        (matrixMul indices (matrixPositivePower indices (matrixValue A) (m+n)) (matrixSlope A)) := by
  induction n generalizing m with
  | zero =>
    simp only [matrixPositivePower, Nat.add_zero, Semiring.natCast_zero]
    grind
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
    simp only [Semiring.natCast_succ]
    grind

private theorem trace_slope_power_factor [CommRing K] (indices : List ι)
    (A : SqMatrix ι (FirstJet K)) (n : Nat) :
    ∃ c : K, (matrixTrace indices (matrixPositivePower indices A n)).slope = ((n : K)+1)*c := by
  cases n with
  | zero =>
    exact ⟨(matrixTrace indices A).slope, by
      simp only [matrixPositivePower, Semiring.natCast_zero]
      grind⟩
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
    simp only [Semiring.natCast_succ]
    grind

private theorem trace_slope_power (indices : List ι) (A : SqMatrix ι Jet) (n : Nat) :
    (n+1 : Int) ∣ (matrixTrace indices (matrixPositivePower indices A n)).slope :=
  trace_slope_power_factor indices A n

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

private def standardMatrix [CommRing K] (t ti : K) (w : BraidWord 3) : SqMatrix (Fin 3) K :=
  fun i j => burauWord t ti w (supported j 1) i

private def foldedMatrix [CommRing K] (t ti : K) (w : BraidWord 3) : SqMatrix Pairing K :=
  fun i j => foldedBurauWord t ti w (supported j 1) i

private abbrev standardJetMatrix := standardMatrix (monomialJet 1) (monomialJet (-1))
private abbrev foldedJetMatrix := foldedMatrix (monomialJet 1) (monomialJet (-1))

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

private theorem standardMatrix_append [CommRing K] (t ti : K) (u v : BraidWord 3) :
    standardMatrix t ti (u++v) = matrixMul standardBasis (standardMatrix t ti u) (standardMatrix t ti v) := by
  have append (u v : BraidWord 3) (a : Column3 K) :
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

private theorem standardJetMatrix_append (u v : BraidWord 3) :
    standardJetMatrix (u++v) = matrixMul standardBasis (standardJetMatrix u) (standardJetMatrix v) :=
  standardMatrix_append ..

private theorem foldedMatrix_append [CommRing K] (t ti : K) (u v : BraidWord 3) :
    foldedMatrix t ti (u++v) = matrixMul foldedBasis (foldedMatrix t ti u) (foldedMatrix t ti v) := by
  have append (u v : BraidWord 3) (a : Column2 K) :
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

private theorem foldedJetMatrix_append (u v : BraidWord 3) :
    foldedJetMatrix (u++v) = matrixMul foldedBasis (foldedJetMatrix u) (foldedJetMatrix v) :=
  foldedMatrix_append ..

private theorem standardMatrix_replicate [CommRing K] (t ti : K) (w : BraidWord 3) (n : Nat) :
    standardMatrix t ti ((List.replicate (n+1) w).flatten) =
      matrixPositivePower standardBasis (standardMatrix t ti w) n := by
  induction n with
  | zero => simp [matrixPositivePower]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, standardMatrix_append, ih, matrixPositivePower]

private theorem standardJetMatrix_replicate (w : BraidWord 3) (n : Nat) :
    standardJetMatrix ((List.replicate (n+1) w).flatten) =
      matrixPositivePower standardBasis (standardJetMatrix w) n :=
  standardMatrix_replicate ..

private theorem foldedMatrix_replicate [CommRing K] (t ti : K) (w : BraidWord 3) (n : Nat) :
    foldedMatrix t ti ((List.replicate (n+1) w).flatten) =
      matrixPositivePower foldedBasis (foldedMatrix t ti w) n := by
  induction n with
  | zero => simp [matrixPositivePower]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, foldedMatrix_append, ih, matrixPositivePower]

private theorem foldedJetMatrix_replicate (w : BraidWord 3) (n : Nat) :
    foldedJetMatrix ((List.replicate (n+1) w).flatten) =
      matrixPositivePower foldedBasis (foldedJetMatrix w) n :=
  foldedMatrix_replicate ..

private theorem standardJetMatrix_trace (w : BraidWord 3) :
    matrixTrace standardBasis (standardJetMatrix w) = laurentJet (standardTracePolynomial w) := by
  rw [(trace_jet w).1]
  simp only [matrixTrace, standardBasis, sumOver, List.foldr_cons, List.foldr_nil,
    standardJetMatrix, standardMatrix, standardBurauTrace]
  grind

private theorem foldedJetMatrix_trace (w : BraidWord 3) :
    matrixTrace foldedBasis (foldedJetMatrix w) = laurentJet (foldedTracePolynomial w) := by
  rw [(trace_jet w).2]
  simp only [matrixTrace, foldedBasis, sumOver, List.foldr_cons, List.foldr_nil,
    foldedJetMatrix, foldedMatrix, foldedBurauTrace]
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

private def oneMatrix [CommRing K] [DecidableEq ι] (q : K) : SqMatrix ι K :=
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

private theorem standardJet_mul_oneMatrix [CommRing K] (q : K) (A : SqMatrix (Fin 3) K) :
    matrixMul standardBasis (oneMatrix q) A = fun i j => q * A i j := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;>
    simp [matrixMul, standardBasis, oneMatrix, sumOver] <;> grind

private theorem foldedJet_mul_oneMatrix [CommRing K] (q : K) (A : SqMatrix Pairing K) :
    matrixMul foldedBasis (oneMatrix q) A = fun i j => q * A i j := by
  funext i j
  cases i <;> simp [matrixMul, foldedBasis, oneMatrix, sumOver] <;> grind

private theorem trace_scale [CommRing K] (indices : List ι) (q : K) (A : SqMatrix ι K) :
    matrixTrace indices (fun i j => q*A i j) = q*matrixTrace indices A := by
  unfold matrixTrace
  simp only [CommSemiring.mul_comm q, sumOver_mul]

private abbrev standardJetTrace (w : BraidWord 3) : Jet := matrixTrace standardBasis (standardJetMatrix w)
private abbrev foldedJetTrace (w : BraidWord 3) : Jet := matrixTrace foldedBasis (foldedJetMatrix w)

private theorem trace_signedFullTwists_weighted [CommRing K] (trace : BraidWord 3 → K)
    (weight : Int → K) (weightZero : weight 0 = 1)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b) (d : Int)
    (positive : ∀ w, trace (positiveFullTwistWord ++ w) = weight d*trace w)
    (negative : ∀ w, trace (ArtinWord.inverseWord positiveFullTwistWord ++ w) = weight (-d)*trace w)
    (w : BraidWord 3) (m : Int) :
    trace (addSignedFullTwists m w) = weight (d*m)*trace w := by
  cases m with
  | ofNat m =>
    induction m with
    | zero =>
      change trace w = weight (d*0)*trace w
      rw [Int.mul_zero, weightZero, Semiring.one_mul]
    | succ m ih =>
      change trace (positiveFullTwistWord ++ addPositiveFullTwists m w) = _
      rw [positive, show addPositiveFullTwists m w = addSignedFullTwists (Int.ofNat m) w by rfl,
        ih, ← Semiring.mul_assoc, ← weightAdd]
      congr 2
      change d+d*(m : Int) = d*((m+1 : Nat) : Int)
      rw [Int.natCast_succ]
      grind
  | negSucc m =>
    induction m with
    | zero =>
      change trace (ArtinWord.inverseWord positiveFullTwistWord ++ w) = _
      rw [negative, show d*Int.negSucc 0 = -d by grind]
    | succ m ih =>
      change trace (ArtinWord.inverseWord positiveFullTwistWord ++
        addSignedFullTwists (Int.negSucc m) w) = _
      rw [negative, ih, ← Semiring.mul_assoc, ← weightAdd]
      congr 2
      rw [show Int.negSucc (m+1) = Int.negSucc m - 1 by omega]
      grind

private theorem trace_signedFullTwists (trace : BraidWord 3 → Jet) (d : Int)
    (positive : ∀ w, trace (positiveFullTwistWord ++ w) = ⟨1, -d⟩*trace w)
    (negative : ∀ w, trace (ArtinWord.inverseWord positiveFullTwistWord ++ w) = ⟨1, d⟩*trace w)
    (w : BraidWord 3) (m : Int) :
    trace (addSignedFullTwists m w) = ⟨1, -d*m⟩*trace w := by
  let weight (e : Int) : Jet := ⟨1, -e⟩
  have add (a b : Int) : weight (a+b) = weight a * weight b := by
    apply jet_ext
    · rfl
    · change -(a+b) = 1*(-b)+(-a)*1
      omega
  have result := trace_signedFullTwists_weighted trace weight rfl add d positive (by
    intro w
    change _ = (⟨1, -(-d)⟩ : Jet)*_
    rw [Int.neg_neg]
    exact negative w) w m
  rw [result]
  change (⟨1, -(d*m)⟩ : Jet)*_ = _
  rw [Int.neg_mul]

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

/-- A signed four-strand full twist contributes twelve times its index to writhe. -/
theorem writhe_signedFullTwist (m : Int) (w : BraidWord 3) :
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

private theorem unitSign_signedFullTwist (m : Int) (w : BraidWord 3) :
    minusOneSign (-((writhe (addSignedFullTwists m w)+1)/2)) =
      minusOneSign (-((writhe w+1)/2)) := by
  rw [writhe_signedFullTwist]
  unfold minusOneSign
  rw [show (-((writhe w+12*m+1)/2)) % 2 = (-((writhe w+1)/2)) % 2 by omega]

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
    have slope : traceSlopeDifference twist = sign :=
      (Rat.intCast_inj.mp necessary).trans (unitSign_signedFullTwist m power)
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

private def foldedDet [CommRing K] (A : SqMatrix Pairing K) : K :=
  A .parallel .parallel*A .nested .nested - A .parallel .nested*A .nested .parallel

private theorem foldedDet_mul [CommRing K] (A B : SqMatrix Pairing K) :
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

/-- The folded trace at minus one obeys the determinant-one
Cayley–Hamilton recurrence on positive powers. -/
theorem foldedTraceAtMinusOneInt_replicate_second_order (w : BraidWord 3) :
    let T (j : Nat) := foldedTraceAtMinusOneInt (List.replicate (j+1) w).flatten
    T 1 = (T 0)^2-2 ∧ ∀ j, T (j+2) = T 0*T (j+1)-T j := by
  let A := matrixValue (foldedJetMatrix w)
  let T (j : Nat) := foldedTraceAtMinusOneInt (List.replicate (j+1) w).flatten
  have eq (j : Nat) : T j = matrixTrace foldedBasis (matrixPositivePower foldedBasis A j) :=
    foldedTraceAtMinusOneInt_power w j
  change T 1 = (T 0)^2-2 ∧ ∀ j, T (j+2) = T 0*T (j+1)-T j
  constructor
  · rw [eq 1, eq 0]
    exact foldedTrace_square A (foldedDet_word w)
  · intro j
    rw [eq (j+2), eq 0, eq (j+1), eq j]
    exact foldedTrace_cayleyHamilton A (matrixPositivePower foldedBasis A j) (foldedDet_word w)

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


private def weightedEval [CommRing K] (weight : Int → K) (p : Polynomial) : K :=
  sumOver p (fun (e, c) => Int.cast c * weight e)

private theorem sumOver_single [CommRing K] [DecidableEq ι] (f : ι → K) (i : ι)
    (indices : List ι) (distinct : indices.Nodup) :
    sumOver indices (fun j => if j = i then f j else 0) = if i ∈ indices then f i else 0 := by
  induction indices with
  | nil => simp [sumOver]
  | cons j indices ih =>
    rw [List.nodup_cons] at distinct
    change (if j = i then f j else 0) + sumOver indices (fun j => if j = i then f j else 0) = _
    rw [ih distinct.2]
    by_cases h : j = i
    · subst j
      simp [distinct.1, Semiring.add_zero]
    · simp [h, Ne.symm h, Semiring.add_comm (0 : K), Semiring.add_zero]

private theorem weightedEval_on_keys [CommRing K] (weight : Int → K) (p : Polynomial)
    (keys : List Int) (distinct : keys.Nodup) (cover : ∀ term ∈ p, term.1 ∈ keys) :
    weightedEval weight p = sumOver keys (fun i => Int.cast (coefficient p i) * weight i) := by
  induction p with
  | nil =>
    change 0 = sumOver keys (fun i => Int.cast (coefficient [] i) * weight i)
    simp only [coefficient, List.map_nil, List.sum_nil, Ring.intCast_zero, Semiring.zero_mul, sumOver_zero]
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    have mem : e ∈ keys := cover (e,c) (by simp)
    change Int.cast c * weight e + weightedEval weight p = _
    rw [ih (fun term member => cover term (by simp [member]))]
    simp only [coefficient, List.map_cons, List.sum_cons, Ring.intCast_add, Semiring.right_distrib]
    rw [sumOver_add]
    change Int.cast c * weight e + _ =
      sumOver keys (fun i => Int.cast (if i = e then c else 0) * weight i) + _
    have term (i : Int) :
        Int.cast (if i = e then c else 0) * weight i = if i = e then Int.cast c * weight i else 0 := by
      split <;> simp [Ring.intCast_zero, Semiring.zero_mul]
    simp only [term, sumOver_single _ _ _ distinct, mem, ↓reduceIte]

private theorem weightedEval_congr [CommRing K] (weight : Int → K) {p q : Polynomial}
    (same : ∀ i, coefficient p i = coefficient q i) : weightedEval weight p = weightedEval weight q := by
  let keys := ((p++q).map Prod.fst).eraseDups
  have covers (term : Int × Int) (member : term ∈ p++q) : term.1 ∈ keys := by
    exact List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  rw [weightedEval_on_keys weight p keys (nodup_eraseDups _) (fun term member => covers term (by simp [member])),
    weightedEval_on_keys weight q keys (nodup_eraseDups _) (fun term member => covers term (by simp [member]))]
  simp only [same]

private theorem weightedEval_addTerm [CommRing K] (weight : Int → K) (p : Polynomial) (e c : Int) :
    weightedEval weight (addTerm e c p) = weightedEval weight p + Int.cast c * weight e := by
  calc
    _ = weightedEval weight ((e,c)::p) := by
      apply weightedEval_congr
      intro i
      rw [coefficient_addTerm]
      exact Int.add_comm ..
    _ = _ := Semiring.add_comm ..

private theorem weightedEval_addShift [CommRing K] (weight : Int → K)
    (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (p q : Polynomial) (d c : Int) :
    weightedEval weight (addShift p q d c) =
      weightedEval weight p + Int.cast c * weight d * weightedEval weight q := by
  induction q generalizing p with
  | nil => simp only [addShift, List.foldl_nil, weightedEval, sumOver, List.foldr_nil]; grind
  | cons term q ih =>
    obtain ⟨e, a⟩ := term
    change weightedEval weight (addShift (addTerm (e+d) (c*a) p) q d c) =
      weightedEval weight p + Int.cast c*weight d*(Int.cast a*weight e + weightedEval weight q)
    rw [ih, weightedEval_addTerm, Ring.intCast_mul, weightAdd]
    grind

private def monomialAtOne (e : Int) : SecondJet := ⟨⟨1, e⟩, ⟨e, e*(e-1)⟩⟩

private theorem monomialAtOne_add (a b : Int) :
    monomialAtOne (a+b) = monomialAtOne a * monomialAtOne b := by
  apply jet_ext <;> apply jet_ext
  · rfl
  · change a+b = 1*b+a*1
    omega
  · change a+b = 1*b+a*1
    omega
  · change (a+b)*(a+b-1) = (1*(b*(b-1))+a*b)+(a*b+(a*(a-1))*1)
    grind

private def standardOneMatrix := standardMatrix (monomialAtOne 1) (monomialAtOne (-1))
private def foldedOneMatrix := foldedMatrix (monomialAtOne 1) (monomialAtOne (-1))
private abbrev standardOneTrace (w : BraidWord 3) : SecondJet := matrixTrace standardBasis (standardOneMatrix w)
private abbrev foldedOneTrace (w : BraidWord 3) : SecondJet := matrixTrace foldedBasis (foldedOneMatrix w)

private theorem weightedTraceMatrices [CommRing K] (weight : Int → K)
    (weightZero : weight 0 = 1) (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (w : BraidWord 3) :
    weightedEval weight (standardTracePolynomial w) =
        matrixTrace standardBasis (standardMatrix (weight 1) (weight (-1)) w) ∧
      weightedEval weight (foldedTracePolynomial w) =
        matrixTrace foldedBasis (foldedMatrix (weight 1) (weight (-1)) w) := by
  have one : weightedEval weight [(0, 1)] = 1 := by
    change (Int.cast (1 : Int) : K)*weight 0+0 = 1
    rw [Ring.intCast_one, weightZero, Semiring.one_mul, Semiring.add_zero]
  have specialized := evaluate_tracePolynomials_by (weightedEval weight) weight rfl
    (weightedEval_addShift weight weightAdd) one weightZero w
  constructor
  · rw [specialized.1]
    simp only [matrixTrace, standardBasis, standardMatrix, sumOver, List.foldr_cons,
      List.foldr_nil, standardBurauTrace]
    grind
  · rw [specialized.2]
    simp only [matrixTrace, foldedBasis, foldedMatrix, sumOver, List.foldr_cons,
      List.foldr_nil, foldedBurauTrace]
    grind

private theorem trace_oneJet (w : BraidWord 3) :
    weightedEval monomialAtOne (standardTracePolynomial w) = standardOneTrace w ∧
      weightedEval monomialAtOne (foldedTracePolynomial w) = foldedOneTrace w :=
  weightedTraceMatrices monomialAtOne rfl monomialAtOne_add w

private theorem standardOne_fullTwist :
    standardOneMatrix positiveFullTwistWord = oneMatrix (monomialAtOne 4) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem standardOne_inverseFullTwist :
    standardOneMatrix (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix (monomialAtOne (-4)) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem foldedOne_fullTwist :
    foldedOneMatrix positiveFullTwistWord = oneMatrix (monomialAtOne 6) := by
  funext i j
  cases i <;> cases j <;> decide +kernel

private theorem foldedOne_inverseFullTwist :
    foldedOneMatrix (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix (monomialAtOne (-6)) := by
  funext i j
  cases i <;> cases j <;> decide +kernel

private theorem scalarMatrix_signedFullTwist_trace [CommRing K] [DecidableEq ι]
    (indices : List ι) (act : BraidWord 3 → SqMatrix ι K) (weight : Int → K)
    (weightZero : weight 0 = 1) (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (append : ∀ u v, act (u++v) = matrixMul indices (act u) (act v))
    (scalar : ∀ (q : K) (A : SqMatrix ι K), matrixMul indices (oneMatrix q) A = fun i j => q*A i j)
    (d : Int) (positive : act positiveFullTwistWord = oneMatrix (weight d))
    (negative : act (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix (weight (-d)))
    (w : BraidWord 3) (m : Int) :
    matrixTrace indices (act (addSignedFullTwists m w)) =
      weight (d*m)*matrixTrace indices (act w) := by
  apply trace_signedFullTwists_weighted (fun w => matrixTrace indices (act w)) weight weightZero weightAdd
  · intro w
    rw [append, positive, scalar, trace_scale]
  · intro w
    rw [append, negative, scalar, trace_scale]

private theorem standardOneTrace_signedTwist (w : BraidWord 3) (m : Int) :
    standardOneTrace (addSignedFullTwists m w) = monomialAtOne (4*m)*standardOneTrace w :=
  scalarMatrix_signedFullTwist_trace standardBasis standardOneMatrix monomialAtOne rfl
    monomialAtOne_add (fun u v => standardMatrix_append _ _ u v) standardJet_mul_oneMatrix 4
    standardOne_fullTwist standardOne_inverseFullTwist w m

private theorem foldedOneTrace_signedTwist (w : BraidWord 3) (m : Int) :
    foldedOneTrace (addSignedFullTwists m w) = monomialAtOne (6*m)*foldedOneTrace w :=
  scalarMatrix_signedFullTwist_trace foldedBasis foldedOneMatrix monomialAtOne rfl
    monomialAtOne_add (fun u v => foldedMatrix_append _ _ u v) foldedJet_mul_oneMatrix 6
    foldedOne_fullTwist foldedOne_inverseFullTwist w m

private theorem trace_power_divisibility (indices : List ι) (A : SqMatrix ι SecondJet) (n : Nat) :
    let tr := matrixTrace indices (matrixPositivePower indices A n)
    (n+1 : Int) ∣ tr.value.slope ∧ (n+1 : Int) ∣ tr.slope.value ∧ (n+1 : Int) ∣ tr.slope.slope := by
  let tr := matrixTrace indices (matrixPositivePower indices A n)
  have inner : tr.value = matrixTrace indices (matrixPositivePower indices (matrixValue A) n) := by
    rw [← matrixPositivePower_value]
    exact sumOver_value ..
  obtain ⟨q, outer⟩ := trace_slope_power_factor indices A n
  have first : (n+1 : Int) ∣ tr.value.slope := by
    rw [inner]
    exact trace_slope_power indices (matrixValue A) n
  have second : (n+1 : Int) ∣ tr.slope.value := ⟨q.value, congrArg (fun x : Jet => x.value) outer⟩
  have third : (n+1 : Int) ∣ tr.slope.slope := ⟨q.slope, by
    have s := congrArg (fun x : Jet => x.slope) outer
    change tr.slope.slope = (n+1 : Int)*q.slope+ (0 : Int)*q.value at s
    simpa using s⟩
  exact ⟨first, second, third⟩

private theorem one_zpow (e : Int) : (1 : Rat)^e = 1 := by
  cases e with
  | ofNat n => exact Semiring.one_pow _
  | negSucc n =>
    rw [Int.negSucc_eq, ← Int.natCast_succ, Rat.zpow_neg, Rat.zpow_natCast,
      Semiring.one_pow, show (1 : Rat)⁻¹ = 1 by decide +kernel]

private theorem weightedEval_atOne_value (p : Polynomial) :
    ((weightedEval monomialAtOne p).value.value : Rat) = evaluate 1 p := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change ((c*1+(weightedEval monomialAtOne p).value.value : Int) : Rat) =
      (c : Rat)*(1 : Rat)^e+evaluate 1 p
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_one, one_zpow, ih]

theorem writhe_odd_of_fourKnot (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) :
    writhe w % 2 = 1 := by
  have length := ClosurePermutation.word_length_parity_of_isKnot ⟨3,w⟩ knot
  change w.length % 2 = 3 % 2 at length
  rw [length_eq_crossingCounts] at length
  rw [writhe_eq_crossingCounts]
  omega

private theorem foldedOneTrace_value_zero (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) :
    (foldedOneTrace w).value.value = 0 := by
  apply Rat.intCast_eq_zero_iff.mp
  rw [← (trace_oneJet w).2, weightedEval_atOne_value, evaluate_foldedTracePolynomial _ (by decide),
    show (1 : Rat)⁻¹ = 1 by decide +kernel]
  have reciprocal := foldedBurauTrace_reciprocal 1 (by decide) w
  rw [show (1 : Rat)⁻¹ = 1 by decide +kernel, ← cast_minusOneSign] at reciprocal
  have odd := writhe_odd_of_fourKnot w knot
  rw [show minusOneSign (writhe w) = -1 by simp [minusOneSign, odd]] at reciprocal
  grind

private theorem unitJones_weighted_trace_identity [CommRing K] (weight : Int → K)
    (weightZero : weight 0 = 1) (weightAdd : ∀ a b, weight (a+b) = weight a * weight b)
    (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let k := (writhe w+1)/2
    let A := matrixTrace standardBasis (standardMatrix (weight 1) (weight (-1)) w)
    let B := matrixTrace foldedBasis (foldedMatrix (weight 1) (weight (-1)) w)
    weightedEval weight [(-2,1),(-1,1),(0,1),(1,1),(2,1)] +
      (weight (-1)+weight 0+weight 1)*A+B = weight (-k)+weight (1-k) := by
  let k := (writhe w+1)/2
  have equality := weightedEval_congr weight (congrFun (unitJones_loopWeightedTracePolynomial w knot unit))
  change weightedEval weight (loopWeightedTracePolynomial w) =
    weightedEval weight [(-k,1),(1-k,1)] at equality
  have rhs : weightedEval weight [(-k,1),(1-k,1)] = weight (-k)+weight (1-k) := by
    change Int.cast (1 : Int)*weight (-k)+(Int.cast (1 : Int)*weight (1-k)+0) = _
    simp only [Ring.intCast_one, Semiring.one_mul, Semiring.add_zero]
  have traces := weightedTraceMatrices weight weightZero weightAdd w
  unfold loopWeightedTracePolynomial at equality
  simp only [weightedEval_addShift weight weightAdd, traces.1, traces.2, Ring.intCast_one,
    Semiring.one_mul, rhs, weightZero] at equality ⊢
  grind

private theorem unitJones_oneJet (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let k := (writhe w+1)/2
    (5+3*(standardOneTrace w).value.value + (foldedOneTrace w).value.value = 2) ∧
      (10+2*(standardOneTrace w).value.value + 3*(standardOneTrace w).slope.slope +
        (foldedOneTrace w).slope.slope = 2*k*k) := by
  let k := (writhe w+1)/2
  let A := standardOneTrace w
  let B := foldedOneTrace w
  have normalized := unitJones_weighted_trace_identity monomialAtOne rfl monomialAtOne_add w knot unit
  change weightedEval monomialAtOne [(-2,1),(-1,1),(0,1),(1,1),(2,1)] +
    (monomialAtOne (-1)+monomialAtOne 0+monomialAtOne 1)*A+B =
      monomialAtOne (-k)+monomialAtOne (1-k) at normalized
  rw [show weightedEval monomialAtOne [(-2,1),(-1,1),(0,1),(1,1),(2,1)] =
      (⟨⟨5,0⟩,⟨0,10⟩⟩ : SecondJet) by decide +kernel,
    show monomialAtOne (-1)+monomialAtOne 0+monomialAtOne 1 =
      (⟨⟨3,0⟩,⟨0,2⟩⟩ : SecondJet) by decide +kernel] at normalized
  change (5+3*A.value.value+B.value.value = 2) ∧
    (10+2*A.value.value+3*A.slope.slope+B.slope.slope = 2*k*k)
  constructor
  · have eq := congrArg (fun x : SecondJet => x.value.value) normalized
    change 5+3*A.value.value+B.value.value = 1+1 at eq
    exact eq
  · have eq := congrArg (fun x : SecondJet => x.slope.slope) normalized
    change 10+(3*A.slope.slope+0*A.slope.value+(0*A.value.slope+2*A.value.value))+B.slope.slope =
      (-k)*(-k-1)+(1-k)*(1-k-1) at eq
    grind

private theorem twist_jet_second (r : Int) (A : SecondJet) :
    (monomialAtOne r*A).slope.slope = A.slope.slope + r*A.slope.value +
      r*A.value.slope + r*(r-1)*A.value.value := by
  change 1*A.slope.slope + r*A.slope.value + (r*A.value.slope + (r*(r-1))*A.value.value) = _
  grind

private theorem dvd_twist_second_offset (n r : Int) (A : SecondJet)
    (derivativeDivisibility : n ∣ A.value.slope ∧ n ∣ A.slope.value ∧ n ∣ A.slope.slope) :
    n ∣ (monomialAtOne r*A).slope.slope - r*(r-1)*A.value.value := by
  obtain ⟨inner, outer, second⟩ := derivativeDivisibility
  rw [twist_jet_second, Int.add_sub_cancel]
  exact Int.dvd_add
    (Int.dvd_add second (Int.dvd_trans outer (Int.dvd_mul_left ..)))
    (Int.dvd_trans inner (Int.dvd_mul_left ..))

private theorem writhe_replicate (w : BraidWord 3) (n : Nat) :
    writhe (List.replicate n w).flatten = (n : Int)*writhe w := by
  induction n with
  | zero => simp [writhe]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, writhe_append, ih, Int.natCast_succ]
    grind

/-- Twisting an n-fold four-strand power adds twelve to its writhe
for every signed full twist. -/
theorem writhe_signedFullTwist_replicate (w : BraidWord 3) (m : Int) (n : Nat) :
    writhe (addSignedFullTwists m (List.replicate n w).flatten) = (n : Int)*writhe w+12*m := by
  rw [writhe_signedFullTwist, writhe_replicate]

/-- At the Burau parameter one, the second-order unit-Jones equation
forces a divisibility constraint on the exponent of a twisted power. -/
theorem dvd_signedFullTwistIndex_of_unitJones_power (w : BraidWord 3) (m : Int) (n : Nat)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    (n : Int) ∣ 15*((4*m)^2-1) := by
  cases n with
  | zero =>
    have emptyKnot := (addSignedFullTwists_isKnot_iff m []).mp knot
    unfold IsKnot at emptyKnot
    rw [ClosurePermutation.componentCount_eq_cycleCount] at emptyKnot
    have impossible : ClosurePermutation.cycleCount ([] : List (Fin 3)) ≠ 1 := by decide +kernel
    exact False.elim (impossible emptyKnot)
  | succ n =>
    let N := (n+1 : Int)
    let power := (List.replicate (n+1) w).flatten
    let twist := addSignedFullTwists m power
    let A := standardOneTrace power
    let B := foldedOneTrace power
    let C := standardOneTrace twist
    let D := foldedOneTrace twist
    let k := (writhe twist+1)/2
    have spectral := unitJones_oneJet twist knot unit
    change (5+3*C.value.value+D.value.value = 2) ∧
      (10+2*C.value.value+3*C.slope.slope+D.slope.slope = 2*k*k) at spectral
    have dValue : D.value.value = 0 := foldedOneTrace_value_zero twist knot
    have cValue : C.value.value = -1 := by have v := spectral.1; omega
    have shiftedA : C = monomialAtOne (4*m)*A := standardOneTrace_signedTwist power m
    have shiftedB : D = monomialAtOne (6*m)*B := foldedOneTrace_signedTwist power m
    have aValue : A.value.value = -1 := by
      rw [shiftedA] at cValue
      change 1*A.value.value = -1 at cValue
      simpa using cValue
    have bValue : B.value.value = 0 := by
      rw [shiftedB] at dValue
      change 1*B.value.value = 0 at dValue
      simpa using dValue
    have vectorA : standardOneMatrix power =
        matrixPositivePower standardBasis (standardOneMatrix w) n :=
      standardMatrix_replicate ..
    have vectorB : foldedOneMatrix power =
        matrixPositivePower foldedBasis (foldedOneMatrix w) n :=
      foldedMatrix_replicate ..
    have odsA := trace_power_divisibility standardBasis (standardOneMatrix w) n
    have odsB := trace_power_divisibility foldedBasis (foldedOneMatrix w) n
    rw [← vectorA] at odsA
    rw [← vectorB] at odsB
    change N ∣ A.value.slope ∧ N ∣ A.slope.value ∧ N ∣ A.slope.slope at odsA
    change N ∣ B.value.slope ∧ N ∣ B.slope.value ∧ N ∣ B.slope.slope at odsB
    have offsetA := dvd_twist_second_offset N (4*m) A odsA
    have offsetB := dvd_twist_second_offset N (6*m) B odsB
    rw [← shiftedA, aValue, Int.mul_neg, Int.mul_one, Int.sub_eq_add_neg, Int.neg_neg] at offsetA
    rw [← shiftedB, bValue, Int.mul_zero, Int.sub_zero] at offsetB
    have combined : N ∣ 3*(C.slope.slope+(4*m)*(4*m-1))+D.slope.slope :=
      Int.dvd_add (Int.dvd_trans offsetA (Int.dvd_mul_left ..)) offsetB
    have exactSecond := spectral.2
    rw [cValue] at exactSecond
    have kEq : 2*k = N*writhe w+12*m+1 := by
      have odd := writhe_odd_of_fourKnot twist knot
      have wr : writhe twist = N*writhe w+12*m := by
        dsimp only [twist, power, N]
        rw [writhe_signedFullTwist, writhe_replicate, Int.natCast_succ]
      change 2*((writhe twist+1)/2) = _
      omega
    have arithmetic :
        2*(3*(C.slope.slope+(4*m)*(4*m-1))+D.slope.slope) -
          N*(writhe w*(N*writhe w+2*(12*m+1))) = 15*((4*m)^2-1) := by
      have square : 4*k*k = (N*writhe w+12*m+1)^2 := by rw [← kEq]; grind
      grind
    rw [Int.natCast_succ, ← arithmetic]
    exact Int.dvd_sub (Int.dvd_trans combined (Int.dvd_mul_left ..)) (Int.dvd_mul_right ..)

/-- If the exponent is coprime to fifteen, the signed twist index satisfies
`(4*m)^2 = 1` modulo the exponent. -/
theorem dvd_signedFullTwistIndex_of_unitJones_power_coprime (w : BraidWord 3) (m : Int) (n : Nat)
    (coprime : Int.gcd (n : Int) 15 = 1)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    (n : Int) ∣ (4*m)^2-1 := by
  have d := Int.dvd_gcd_mul_iff_dvd_mul.mpr (dvd_signedFullTwistIndex_of_unitJones_power w m n knot unit)
  simpa only [coprime, Int.natCast_one, Int.one_mul] using d

/-- For seventh powers, only twist indices congruent to two or five
can meet the second-order unit-Jones condition. -/
theorem signedFullTwist_seventhPower_residue (w : BraidWord 3) (m : Int)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate 7 w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate 7 w).flatten⟩ = oneCoefficient) :
    m % 7 = 2 ∨ m % 7 = 5 := by
  have dividend := dvd_signedFullTwistIndex_of_unitJones_power_coprime w m 7 (by decide) knot unit
  let r := m%7
  let q := m/7
  have mq : m-r = 7*q := by dsimp [r,q]; omega
  have difference : (4*m)^2-1 - (4*r)^2+1 = 7*(16*q*(m+r)) := by
    calc
      _ = 16*(m-r)*(m+r) := by grind
      _ = _ := by rw [mq]; grind
  have subtract : (7 : Int) ∣ (4*m)^2-1 - ((4*r)^2-1) := by
    have eq : (4*m)^2-1 - ((4*r)^2-1) = (4*m)^2-1 - (4*r)^2+1 := by omega
    rw [eq, difference]
    exact Int.dvd_mul_right ..
  have reduced : (7 : Int) ∣ (4*r)^2-1 := by
    have h := Int.dvd_sub dividend subtract
    change (7 : Int) ∣ (4*m)^2-1 - ((4*m)^2-1 - ((4*r)^2-1)) at h
    simpa only [Int.sub_sub_self] using h
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by dsimp [r]; omega
  change r = 2 ∨ r = 5
  rcases cases with h | h | h | h | h | h | h <;> rw [h] at reduced ⊢ <;> first | decide | omega

/-- For exponents coprime to fifteen, combining the two derivative
specializations also restricts the folded trace of the untwisted power. -/
theorem dvd_foldedTraceAtMinusOneInt_product_of_unitJones_signedPower (w : BraidWord 3)
    (m : Int) (n : Nat) (positive : 0 < n) (coprime : Int.gcd (n : Int) 15 = 1)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let tau := foldedTraceAtMinusOneInt (List.replicate n w).flatten
    (n : Int) ∣ tau*(tau-4) := by
  let power := (List.replicate n w).flatten
  let tau := foldedTraceAtMinusOneInt power
  let sign := minusOneSign (-((writhe power+1)/2))
  let correction := 2*m*(2-tau)
  have congruence : (n : Int) ∣ sign-correction :=
    unitJones_signedFullTwist_power_congruence w m n positive knot unit
  have squareSign : sign*sign = 1 := by
    unfold sign minusOneSign
    split <;> decide
  have prod := Int.dvd_trans congruence (Int.dvd_mul_right (sign-correction) (sign+correction))
  have squared := Int.dvd_trans prod (Int.dvd_mul_left (-4) ((sign-correction)*(sign+correction)))
  have expand : -4*((sign-correction)*(sign+correction)) = (4*m)^2*(2-tau)^2-4 := by
    show -4*((sign-2*m*(2-tau))*(sign+2*m*(2-tau))) = _
    grind
  rw [expand] at squared
  have index := dvd_signedFullTwistIndex_of_unitJones_power_coprime w m n coprime knot unit
  have adjust := Int.dvd_trans index (Int.dvd_mul_right ((4*m)^2-1) ((2-tau)^2))
  have h := Int.dvd_sub squared adjust
  change (n : Int) ∣ tau*(tau-4)
  rwa [show (4*m)^2*(2-tau)^2-4 - (((4*m)^2-1)*(2-tau)^2) = tau*(tau-4) by grind] at h


-- The variable is u with t = -u. Derivative order two is unaffected by
-- that change of variable.
private def reflectedMonomialAtOne (e : Int) : SecondJet :=
  Int.cast (minusOneSign e)*monomialAtOne e

private theorem minusOneSign_add (a b : Int) : minusOneSign (a+b) = minusOneSign a*minusOneSign b := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul, cast_minusOneSign, cast_minusOneSign, cast_minusOneSign, Rat.zpow_add (by decide)]

private theorem reflectedMonomialAtOne_add (a b : Int) :
    reflectedMonomialAtOne (a+b) = reflectedMonomialAtOne a * reflectedMonomialAtOne b := by
  unfold reflectedMonomialAtOne
  rw [minusOneSign_add, Ring.intCast_mul, monomialAtOne_add]
  grind

private abbrev standardReflectedMatrix := standardMatrix (reflectedMonomialAtOne 1) (reflectedMonomialAtOne (-1))
private abbrev foldedReflectedMatrix := foldedMatrix (reflectedMonomialAtOne 1) (reflectedMonomialAtOne (-1))
private abbrev standardReflectedTrace (w : BraidWord 3) : SecondJet :=
  matrixTrace standardBasis (standardReflectedMatrix w)
private abbrev foldedReflectedTrace (w : BraidWord 3) : SecondJet :=
  matrixTrace foldedBasis (foldedReflectedMatrix w)

private theorem standardReflected_fullTwist :
    standardReflectedMatrix positiveFullTwistWord = oneMatrix (monomialAtOne 4) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem standardReflected_inverseFullTwist :
    standardReflectedMatrix (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix (monomialAtOne (-4)) := by
  funext i j
  rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl <;> decide +kernel

private theorem foldedReflected_fullTwist :
    foldedReflectedMatrix positiveFullTwistWord = oneMatrix (monomialAtOne 6) := by
  funext i j
  cases i <;> cases j <;> decide +kernel

private theorem foldedReflected_inverseFullTwist :
    foldedReflectedMatrix (ArtinWord.inverseWord positiveFullTwistWord) = oneMatrix (monomialAtOne (-6)) := by
  funext i j
  cases i <;> cases j <;> decide +kernel

private theorem standardReflectedTrace_signedTwist (w : BraidWord 3) (m : Int) :
    standardReflectedTrace (addSignedFullTwists m w) = monomialAtOne (4*m)*standardReflectedTrace w :=
  scalarMatrix_signedFullTwist_trace standardBasis standardReflectedMatrix monomialAtOne rfl
    monomialAtOne_add (fun u v => standardMatrix_append _ _ u v) standardJet_mul_oneMatrix 4
    standardReflected_fullTwist standardReflected_inverseFullTwist w m

private theorem foldedReflectedTrace_signedTwist (w : BraidWord 3) (m : Int) :
    foldedReflectedTrace (addSignedFullTwists m w) = monomialAtOne (6*m)*foldedReflectedTrace w :=
  scalarMatrix_signedFullTwist_trace foldedBasis foldedReflectedMatrix monomialAtOne rfl
    monomialAtOne_add (fun u v => foldedMatrix_append _ _ u v) foldedJet_mul_oneMatrix 6
    foldedReflected_fullTwist foldedReflected_inverseFullTwist w m

private theorem weightedEval_reflected_value (p : Polynomial) :
    (weightedEval reflectedMonomialAtOne p).value.value = (laurentJet p).value := by
  induction p with
  | nil => rfl
  | cons term p ih =>
    obtain ⟨e, c⟩ := term
    change c*(minusOneSign e*1)+(weightedEval reflectedMonomialAtOne p).value.value =
      c*minusOneSign e+(laurentJet p).value
    rw [ih, Int.mul_one]

private theorem reflectedTrace_values (w : BraidWord 3) :
    (standardReflectedTrace w).value.value = 1 + foldedTraceAtMinusOneInt w ∧
      (foldedReflectedTrace w).value.value = foldedTraceAtMinusOneInt w := by
  have evaluations := weightedTraceMatrices reflectedMonomialAtOne rfl reflectedMonomialAtOne_add w
  change weightedEval reflectedMonomialAtOne (standardTracePolynomial w) = standardReflectedTrace w ∧
    weightedEval reflectedMonomialAtOne (foldedTracePolynomial w) = foldedReflectedTrace w at evaluations
  have h3 := standardJetTrace_value w
  change (matrixTrace standardBasis (standardJetMatrix w)).value = _ at h3
  rw [standardJetMatrix_trace] at h3
  have h2 : (laurentJet (foldedTracePolynomial w)).value = foldedTraceAtMinusOneInt w := by
    unfold foldedTraceAtMinusOneInt foldedJetTrace
    rw [foldedJetMatrix_trace]
  constructor
  · rw [← evaluations.1, weightedEval_reflected_value, h3]
  · rw [← evaluations.2, weightedEval_reflected_value, h2]

private theorem reflectedMonomialAtOne_second (e : Int) :
    (reflectedMonomialAtOne e).slope.slope = minusOneSign e*e*(e-1) := by
  change minusOneSign e*(e*(e-1))+0*e+(0*e+0*1) = _
  grind

private theorem unitJones_reflectedJet_second (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    let k := (writhe w+1)/2
    6-2*(standardReflectedTrace w).value.value-(standardReflectedTrace w).slope.slope+
      (foldedReflectedTrace w).slope.slope = 2*k*minusOneSign (-k) := by
  let k := (writhe w+1)/2
  let A := standardReflectedTrace w
  let B := foldedReflectedTrace w
  have normalized := unitJones_weighted_trace_identity reflectedMonomialAtOne rfl
    reflectedMonomialAtOne_add w knot unit
  change weightedEval reflectedMonomialAtOne [(-2,1),(-1,1),(0,1),(1,1),(2,1)] +
    (reflectedMonomialAtOne (-1)+reflectedMonomialAtOne 0+reflectedMonomialAtOne 1)*A+B =
      reflectedMonomialAtOne (-k)+reflectedMonomialAtOne (1-k) at normalized
  rw [show weightedEval reflectedMonomialAtOne [(-2,1),(-1,1),(0,1),(1,1),(2,1)] =
      (⟨⟨1,0⟩,⟨0,6⟩⟩ : SecondJet) by decide +kernel,
    show reflectedMonomialAtOne (-1)+reflectedMonomialAtOne 0+reflectedMonomialAtOne 1 =
      (⟨⟨-1,0⟩,⟨0,-2⟩⟩ : SecondJet) by decide +kernel] at normalized
  have eq := congrArg (fun x : SecondJet => x.slope.slope) normalized
  change 6+((-1)*A.slope.slope+0*A.slope.value+(0*A.value.slope+(-2)*A.value.value))+B.slope.slope =
    (reflectedMonomialAtOne (-k)).slope.slope +
      (reflectedMonomialAtOne (1-k)).slope.slope at eq
  have sign : minusOneSign (1-k) = -minusOneSign (-k) := by
    rw [Int.sub_eq_add_neg, minusOneSign_add, show minusOneSign 1 = -1 from rfl, Int.neg_mul, Int.one_mul]
  rw [reflectedMonomialAtOne_second, reflectedMonomialAtOne_second, sign] at eq
  grind


private theorem dvd_second_reflected_trace_expression (w : BraidWord 3) (m : Int) (n : Nat)
    (positive : 0 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let tau := foldedTraceAtMinusOneInt power
    let sign := minusOneSign (-((writhe power+1)/2))
    (n : Int) ∣ 4-2*tau - (4*m)*(4*m-1)*(1+tau) + (6*m)*(6*m-1)*tau - (12*m+1)*sign := by
  cases n with
  | zero => omega
  | succ n =>
    let N := (n+1 : Int)
    let power := (List.replicate (n+1) w).flatten
    let twist := addSignedFullTwists m power
    let A := standardReflectedTrace power
    let B := foldedReflectedTrace power
    let C := standardReflectedTrace twist
    let D := foldedReflectedTrace twist
    let tau := foldedTraceAtMinusOneInt power
    let sign := minusOneSign (-((writhe power+1)/2))
    let k := (writhe twist+1)/2
    have shiftedA : C = monomialAtOne (4*m)*A := standardReflectedTrace_signedTwist power m
    have shiftedB : D = monomialAtOne (6*m)*B := foldedReflectedTrace_signedTwist power m
    have base := reflectedTrace_values power
    change A.value.value = 1+tau ∧ B.value.value = tau at base
    have cValue : C.value.value = 1+tau := by
      rw [shiftedA]
      change 1*A.value.value = _
      rw [Int.one_mul, base.1]
    have matrixA : standardReflectedMatrix power =
        matrixPositivePower standardBasis (standardReflectedMatrix w) n :=
      standardMatrix_replicate ..
    have matrixB : foldedReflectedMatrix power =
        matrixPositivePower foldedBasis (foldedReflectedMatrix w) n :=
      foldedMatrix_replicate ..
    have dividesA := trace_power_divisibility standardBasis (standardReflectedMatrix w) n
    have dividesB := trace_power_divisibility foldedBasis (foldedReflectedMatrix w) n
    rw [← matrixA] at dividesA
    rw [← matrixB] at dividesB
    change N ∣ A.value.slope ∧ N ∣ A.slope.value ∧ N ∣ A.slope.slope at dividesA
    change N ∣ B.value.slope ∧ N ∣ B.slope.value ∧ N ∣ B.slope.slope at dividesB
    have offsetA := dvd_twist_second_offset N (4*m) A dividesA
    have offsetB := dvd_twist_second_offset N (6*m) B dividesB
    rw [← shiftedA, base.1] at offsetA
    rw [← shiftedB, base.2] at offsetB
    have second := unitJones_reflectedJet_second twist knot unit
    change 6-2*C.value.value-C.slope.slope+D.slope.slope =
      2*k*minusOneSign (-((writhe twist+1)/2)) at second
    rw [cValue, unitSign_signedFullTwist m power] at second
    change 6-2*(1+tau)-C.slope.slope+D.slope.slope = 2*k*sign at second
    have kEq : 2*k = N*writhe w+12*m+1 := by
      have odd := writhe_odd_of_fourKnot twist knot
      have wr : writhe twist = N*writhe w+12*m := by
        dsimp only [twist, power, N]
        rw [writhe_signedFullTwist, writhe_replicate, Int.natCast_succ]
      change 2*((writhe twist+1)/2) = _
      omega
    rw [kEq] at second
    have combined := Int.dvd_sub offsetA offsetB
    have augmented := Int.dvd_add combined (Int.dvd_mul_right N (writhe w*sign))
    change N ∣ 4-2*tau - (4*m)*(4*m-1)*(1+tau) + (6*m)*(6*m-1)*tau - (12*m+1)*sign
    have eq : 4-2*tau - (4*m)*(4*m-1)*(1+tau) + (6*m)*(6*m-1)*tau - (12*m+1)*sign =
        (C.slope.slope - (4*m)*(4*m-1)*(1+tau)) - (D.slope.slope - (6*m)*(6*m-1)*tau) +
          N*(writhe w*sign) := by grind
    rw [eq]
    exact augmented

/-- After the first-order constraint has been substituted, the second
derivative at minus one gives a quadratic relation in the trace and twist. -/
private theorem dvd_signedPower_reflected_quadratic (w : BraidWord 3) (m : Int) (n : Nat)
    (positive : 0 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let c := 4-2*foldedTraceAtMinusOneInt power
    let sign := minusOneSign (-((writhe power+1)/2))
    (n : Int) ∣ c+24*m^2-22*sign*m := by
  let power := (List.replicate n w).flatten
  let tau := foldedTraceAtMinusOneInt power
  let c := 4-2*tau
  let sign := minusOneSign (-((writhe power+1)/2))
  have first : (n : Int) ∣ sign-2*m*(2-tau) :=
    unitJones_signedFullTwist_power_congruence w m n positive knot unit
  have second := dvd_second_reflected_trace_expression w m n positive knot unit
  change (n : Int) ∣ 4-2*tau - (4*m)*(4*m-1)*(1+tau) + (6*m)*(6*m-1)*tau -
    (12*m+1)*sign at second
  have correction := Int.dvd_trans first (Int.dvd_mul_right (sign-2*m*(2-tau)) (1-10*m))
  have combined := Int.dvd_add second correction
  change (n : Int) ∣ c+24*m^2-22*sign*m
  have eq : c+24*m^2-22*sign*m =
      (4-2*tau - (4*m)*(4*m-1)*(1+tau) + (6*m)*(6*m-1)*tau - (12*m+1)*sign) +
        (sign-2*m*(2-tau))*(1-10*m) := by
    change (4-2*tau)+24*m^2-22*sign*m = _
    grind
  rw [eq]
  exact combined

/-- The unit-Jones equations at minus one give a factored cubic
congruence for the signed twist index, for every positive exponent. -/
theorem dvd_signedFullTwistIndex_of_unitJones_power_reflected (w : BraidWord 3)
    (m : Int) (n : Nat) (positive : 0 < n)
    (knot : IsKnot ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩)
    (unit : jonesCoefficient ⟨3, addSignedFullTwists m (List.replicate n w).flatten⟩ = oneCoefficient) :
    let power := (List.replicate n w).flatten
    let sign : Int := if (-((writhe power+1)/2)) % 2 = 0 then 1 else -1
    let u := sign*m
    (n : Int) ∣ (4*u-1)*(6*u^2-4*u-1) := by
  let power := (List.replicate n w).flatten
  let tau := foldedTraceAtMinusOneInt power
  let c := 4-2*tau
  let sign := minusOneSign (-((writhe power+1)/2))
  let u := sign*m
  have signSquare : sign*sign = 1 := by
    unfold sign minusOneSign
    split <;> decide
  have first : (n : Int) ∣ sign-2*m*(2-tau) :=
    unitJones_signedFullTwist_power_congruence w m n positive knot unit
  have second := dvd_signedPower_reflected_quadratic w m n positive knot unit
  change (n : Int) ∣ c+24*m^2-22*sign*m at second
  have scaleA := Int.dvd_trans first (Int.dvd_mul_left sign (sign-2*m*(2-tau)))
  have scaleB := Int.dvd_trans second (Int.dvd_mul_left u (c+24*m^2-22*sign*m))
  have combined := Int.dvd_add scaleA scaleB
  change (n : Int) ∣ (4*u-1)*(6*u^2-4*u-1)
  have eq : (4*u-1)*(6*u^2-4*u-1) =
      sign*(sign-2*m*(2-tau))+u*(c+24*m^2-22*sign*m) := by
    change (4*(sign*m)-1)*(6*(sign*m)^2-4*(sign*m)-1) =
      sign*(sign-2*m*(2-tau))+(sign*m)*((4-2*tau)+24*m^2-22*sign*m)
    grind
  rw [eq]
  exact combined

private theorem generic_matrixPositivePower_eq {I K : Type} [CommRing K] (indices : List I) (A : SqMatrix I K) (j : Nat) :
    MatrixTraceDerivatives.matrixPositivePower indices A j = matrixPositivePower indices A j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change MatrixTraceDerivatives.matrixMul indices A
      (MatrixTraceDerivatives.matrixPositivePower indices A j) = matrixMul indices A (matrixPositivePower indices A j)
    rw [ih]
    rfl

/-- Each trace coefficient of a positive braid power, multiplied by its
Laurent degree, is divisible by the power exponent. -/
theorem power_dvd_eulerTraceCoefficients (w : BraidWord 3) (n : Nat) (positive : 0 < n) (e : Int) :
    let power := (List.replicate n w).flatten
    (n : Int) ∣ e*coefficient (standardTracePolynomial power) e ∧
      (n : Int) ∣ e*coefficient (foldedTracePolynomial power) e := by
  cases n with
  | zero => omega
  | succ n =>
    let power := (List.replicate (n+1) w).flatten
    have evaluation := weightedTraceMatrices eulerJet eulerJet_zero eulerJet_add power
    have sameEval (p : Polynomial) : SparseLaurent.weightedEval eulerJet p = weightedEval eulerJet p := rfl
    have sameTrace {I K : Type} [CommRing K] (indices : List I) (A : SqMatrix I K) :
        MatrixTraceDerivatives.matrixTrace indices A = matrixTrace indices A := rfl
    have standard : SparseLaurent.weightedEval eulerJet (standardTracePolynomial power) =
        MatrixTraceDerivatives.matrixTrace standardBasis
          (MatrixTraceDerivatives.matrixPositivePower standardBasis (standardMatrix (eulerJet 1) (eulerJet (-1)) w) n) := by
      rw [sameEval, generic_matrixPositivePower_eq, sameTrace, ← standardMatrix_replicate]
      exact evaluation.1
    have folded : SparseLaurent.weightedEval eulerJet (foldedTracePolynomial power) =
        MatrixTraceDerivatives.matrixTrace foldedBasis
          (MatrixTraceDerivatives.matrixPositivePower foldedBasis (foldedMatrix (eulerJet 1) (eulerJet (-1)) w) n) := by
      rw [sameEval, generic_matrixPositivePower_eq, sameTrace, ← foldedMatrix_replicate]
      exact evaluation.2
    exact ⟨dvd_eulerCoefficient_of_trace_power _ _ _ n standard e,
      dvd_eulerCoefficient_of_trace_power _ _ _ n folded e⟩

/-- At Laurent degree `5*e`, each trace coefficient of a fifth power
is congruent modulo five to the corresponding seed coefficient in degree `e`. -/
theorem fifthPower_traceCoefficients_congruence (w : BraidWord 3) (e : Int) :
    let power := (List.replicate 5 w).flatten
    ((5 : Int) ∣ coefficient (standardTracePolynomial power) (5*e)-
      coefficient (standardTracePolynomial w) e) ∧
    ((5 : Int) ∣ coefficient (foldedTracePolynomial power) (5*e)-
      coefficient (foldedTracePolynomial w) e) := by
  let power := (List.replicate 5 w).flatten
  have evaluation (v : BraidWord 3) :
      ofPolynomial (standardTracePolynomial v) =
        matrixTrace standardBasis (standardMatrix (monomial 1) (monomial (-1)) v) ∧
      ofPolynomial (foldedTracePolynomial v) =
        matrixTrace foldedBasis (foldedMatrix (monomial 1) (monomial (-1)) v) := by
    have weighted := weightedTraceMatrices monomial monomial_zero monomial_add v
    rw [←weightedEval_monomial, ←weightedEval_monomial]
    exact weighted
  constructor
  · apply dvd_coefficient_sub_of_fifth_factor
    obtain ⟨r,trace⟩ := MatrixTraceDerivatives.matrixTrace_fifth_factor_fin3
      (standardMatrix (monomial 1) (monomial (-1)) w)
    change MatrixTraceDerivatives.matrixTrace standardBasis
      (MatrixTraceDerivatives.matrixPositivePower standardBasis
        (standardMatrix (monomial 1) (monomial (-1)) w) 4) =
      _+5*r at trace
    rw [generic_matrixPositivePower_eq] at trace
    change matrixTrace standardBasis (matrixPositivePower standardBasis
      (standardMatrix (monomial 1) (monomial (-1)) w) 4) =
      (matrixTrace standardBasis (standardMatrix (monomial 1) (monomial (-1)) w))^5+5*r at trace
    rw [← standardMatrix_replicate, ←(evaluation power).1, ←(evaluation w).1] at trace
    exact ⟨r,trace⟩
  · apply dvd_coefficient_sub_of_fifth_factor
    obtain ⟨r,trace⟩ := MatrixTraceDerivatives.matrixTrace_fifth_factor_pairing
      (foldedMatrix (monomial 1) (monomial (-1)) w)
    change MatrixTraceDerivatives.matrixTrace foldedBasis
      (MatrixTraceDerivatives.matrixPositivePower foldedBasis
        (foldedMatrix (monomial 1) (monomial (-1)) w) 4) =
      _+5*r at trace
    rw [generic_matrixPositivePower_eq] at trace
    change matrixTrace foldedBasis (matrixPositivePower foldedBasis
      (foldedMatrix (monomial 1) (monomial (-1)) w) 4) =
      (matrixTrace foldedBasis (foldedMatrix (monomial 1) (monomial (-1)) w))^5+5*r at trace
    rw [← foldedMatrix_replicate, ←(evaluation power).2, ←(evaluation w).2] at trace
    exact ⟨r,trace⟩

private theorem foldedDet_laurent (w : BraidWord 3) :
    foldedDet (foldedMatrix (monomial 1) (monomial (-1)) w) =
      Int.cast (minusOneSign (writhe w))*monomial (writhe w) := by
  induction w with
  | nil =>
    rw [show writhe ([] : BraidWord 3) = 0 by rfl,monomial_zero]
    simp [foldedDet,foldedMatrix,foldedBurauWord,supported,minusOneSign] <;> grind only
  | cons c w ih =>
    change foldedDet (foldedMatrix (monomial 1) (monomial (-1)) ([c]++w)) = _
    rw [foldedMatrix_append,foldedDet_mul,ih,
      show writhe (c::w) = c.sign.exponent+writhe w by rfl,monomial_add,minusOneSign_add,Ring.intCast_mul]
    have single : foldedDet (foldedMatrix (monomial 1) (monomial (-1)) [c]) =
        Int.cast (minusOneSign c.sign.exponent)*monomial c.sign.exponent := by
      obtain ⟨i,sign⟩ := c
      rcases fin_three i with rfl | rfl | rfl <;> cases sign <;>
        simp [foldedDet,foldedMatrix,foldedBurauWord,burauGenerator2,foldCrossing,supported,Sign.exponent,
          minusOneSign] <;> grind only
    rw [single]
    grind only

/-- The folded Laurent trace of a fifth power is the quadratic Newton
polynomial of the seed trace, with determinant `(-t)^writhe`. -/
theorem foldedTracePolynomial_five_eq (w : BraidWord 3) :
    let s := ofPolynomial (foldedTracePolynomial w)
    let d := (Int.cast (parity w) : Laurent)*monomial (writhe w)
    ofPolynomial (foldedTracePolynomial (List.replicate 5 w).flatten) =
      s^5-5*(s^3*d)+5*(s*d^2) := by
  let a := foldedMatrix (monomial 1) (monomial (-1)) w
  have evaluation (v : BraidWord 3) : ofPolynomial (foldedTracePolynomial v) =
      matrixTrace foldedBasis (foldedMatrix (monomial 1) (monomial (-1)) v) := by
    rw [← SparseLaurent.weightedEval_monomial]
    exact (weightedTraceMatrices monomial monomial_zero monomial_add v).2
  have power := MatrixTraceDerivatives.matrixTrace_fifth_pairing a
  change MatrixTraceDerivatives.matrixTrace foldedBasis
    (MatrixTraceDerivatives.matrixPositivePower foldedBasis a 4) =
    (matrixTrace foldedBasis a)^5-5*((matrixTrace foldedBasis a)^3*foldedDet a)+
      5*(matrixTrace foldedBasis a*(foldedDet a)^2) at power
  rw [generic_matrixPositivePower_eq] at power
  change matrixTrace foldedBasis (matrixPositivePower foldedBasis a 4) = _ at power
  rw [← foldedMatrix_replicate,foldedDet_laurent,← evaluation,← evaluation] at power
  exact power

private theorem standardMatrix_fullTwistAt (t : Rat) (ht : t ≠ 0) (s : Sign) :
    standardMatrix t t⁻¹ (signedFullTwistBasisWord s) = oneMatrix (t^(4*s.exponent)) := by
  funext i j
  change burauWord t t⁻¹ (signedFullTwistBasisWord s) (supported j 1) i =
    if i=j then t^(4*s.exponent) else 0
  rw [burauWord_fullTwist_basis t ht]
  by_cases same : i=j <;> simp [same, supported]

private theorem foldedMatrix_fullTwistAt (t : Rat) (ht : t ≠ 0) (s : Sign) :
    foldedMatrix t t⁻¹ (signedFullTwistBasisWord s) = oneMatrix (t^(6*s.exponent)) := by
  funext i j
  change foldedBurauWord t t⁻¹ (signedFullTwistBasisWord s) (supported j 1) i =
    if i=j then t^(6*s.exponent) else 0
  rw [foldedBurauWord_fullTwist_basis t ht]
  by_cases same : i=j <;> simp [same, supported]

/-- Integral full twists scale the two Burau trace blocks by their central monomials. -/
theorem evaluate_fullTwistTracePolynomials (t : Rat) (ht : t ≠ 0)
    (w : BraidWord 3) (m : Int) :
    evaluate t (standardTracePolynomial (addSignedFullTwists m w)) = t^(4*m)*evaluate t (standardTracePolynomial w) ∧
      evaluate t (foldedTracePolynomial (addSignedFullTwists m w)) = t^(6*m)*evaluate t (foldedTracePolynomial w) := by
  have std := scalarMatrix_signedFullTwist_trace standardBasis (standardMatrix t t⁻¹) (fun d => t^d)
    (Rat.zpow_zero _) (Rat.zpow_add ht) (standardMatrix_append t t⁻¹) standardJet_mul_oneMatrix 4
    (standardMatrix_fullTwistAt t ht .positive) (standardMatrix_fullTwistAt t ht .negative) w m
  have fold := scalarMatrix_signedFullTwist_trace foldedBasis (foldedMatrix t t⁻¹) (fun d => t^d)
    (Rat.zpow_zero _) (Rat.zpow_add ht) (foldedMatrix_append t t⁻¹) foldedJet_mul_oneMatrix 6
    (foldedMatrix_fullTwistAt t ht .positive) (foldedMatrix_fullTwistAt t ht .negative) w m
  rw [evaluate_standardTracePolynomial t ht, evaluate_standardTracePolynomial t ht,
    evaluate_foldedTracePolynomial t ht, evaluate_foldedTracePolynomial t ht]
  constructor
  · simpa only [matrixTrace, standardMatrix, standardBasis, standardBurauTrace, sumOver,
      List.foldr_cons, List.foldr_nil, Rat.add_zero, Rat.add_assoc] using std
  · simpa only [matrixTrace, foldedMatrix, foldedBasis, foldedBurauTrace, sumOver,
      List.foldr_cons, List.foldr_nil, Rat.add_zero] using fold

/-- Coefficients of the four-strand unit-Jones equation after a signed full twist. -/
theorem unitJones_signedFullTwist_trace_coefficient (w : BraidWord 3) (m e : Int)
    (knot : IsKnot ⟨3,addSignedFullTwists m w⟩)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists m w⟩ = oneCoefficient) :
    let k := (writhe (addSignedFullTwists m w)+1)/2
    coefficient [(-2,1),(-1,1),(0,1),(1,1),(2,1)] e +
      coefficient (standardTracePolynomial w) (e-4*m+1) +
      coefficient (standardTracePolynomial w) (e-4*m) +
      coefficient (standardTracePolynomial w) (e-4*m-1) +
      coefficient (foldedTracePolynomial w) (e-6*m) =
        (if e = -k then 1 else 0)+(if e = 1-k then 1 else 0) := by
  let base : Polynomial := [(-2,1),(-1,1),(0,1),(1,1),(2,1)]
  let p := standardTracePolynomial w
  let q := foldedTracePolynomial w
  let shifted := addShift (addShift (addShift (addShift base p (4*m-1) 1) p (4*m) 1) p (4*m+1) 1) q (6*m) 1
  have shift : coefficient (loopWeightedTracePolynomial (addSignedFullTwists m w)) = coefficient shifted := by
    apply coefficient_eq_of_evaluations
    intro t ht
    obtain ⟨std, fold⟩ := evaluate_fullTwistTracePolynomials t ht w m
    simp only [loopWeightedTracePolynomial, shifted, p, q, base, evaluate_addShift _ ht,
      std, fold, Rat.intCast_one, Rat.one_mul, Rat.zpow_zero]
    rw [Int.sub_eq_add_neg, Rat.zpow_add ht (4*m) (-1), Rat.zpow_add ht (4*m) 1]
    grind only
  have h := unitJones_loopWeightedTracePolynomial (addSignedFullTwists m w) knot unit
  have eq := congrFun (shift.symm.trans h) e
  simpa only [shifted, coefficient_addShift, Int.one_mul, show e-(4*m-1) = e-4*m+1 by omega,
    show e-(4*m+1) = e-4*m-1 by omega, show ∀ a b : Int,
      coefficient [(a,1),(b,1)] e = (if e=a then 1 else 0)+(if e=b then 1 else 0) by
        intro a b; simp [coefficient]] using eq

end Jones.TL₄
