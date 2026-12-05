import Proofs.FiniteRingSum

/-! Cyclicity makes each positive-order derivative through order two of the
trace of a matrix power divisible by the exponent. -/

namespace Jones.MatrixTraceDerivatives

open Lean.Grind FiniteRingSum
attribute [local instance] Lean.Grind.Ring.intCast Lean.Grind.Semiring.natCast

structure FirstJet (K : Type) where
  value : K
  slope : K
  deriving DecidableEq, Inhabited

abbrev Jet := FirstJet Int
abbrev SecondJet := FirstJet Jet

private def jetPow [CommRing K] (a : FirstJet K) : Nat → FirstJet K
  | 0 => ⟨1, 0⟩
  | n+1 =>
    let b := jetPow a n
    ⟨b.value * a.value, b.value * a.slope + b.slope * a.value⟩

private theorem jet_ext {a b : FirstJet K} (value : a.value = b.value) (slope : a.slope = b.slope) :
    a = b := by cases a; cases b; congr

instance [CommRing K] : CommRing (FirstJet K) where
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

theorem jetSlope_mul [CommRing K] (a b : FirstJet K) :
    (a*b).slope = a.value*b.slope+a.slope*b.value := rfl

theorem jetValue_add [CommRing K] (a b : FirstJet K) :
    (a+b).value = a.value+b.value := rfl

theorem jetSlope_add [CommRing K] (a b : FirstJet K) :
    (a+b).slope = a.slope+b.slope := rfl

theorem jetSlope_sub [CommRing K] (a b : FirstJet K) :
    (a-b).slope = a.slope-b.slope := rfl

abbrev SqMatrix (ι K : Type) := ι → ι → K

def matrixMul [CommRing K] (indices : List ι) (A B : SqMatrix ι K) : SqMatrix ι K :=
  fun i j => sumOver indices (fun k => A i k*B k j)

def matrixTrace [CommRing K] (indices : List ι) (A : SqMatrix ι K) : K :=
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

theorem sumOver_value [CommRing K] (indices : List ι) (f : ι → FirstJet K) :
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
def matrixPositivePower [CommRing K] (indices : List ι) (A : SqMatrix ι K) :
    Nat → SqMatrix ι K
  | 0 => A
  | n+1 => matrixMul indices A (matrixPositivePower indices A n)

theorem matrixPositivePower_mul [CommRing K] (indices : List ι) (A : SqMatrix ι K)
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

def monomialAtOne (e : Int) : SecondJet := ⟨⟨1, e⟩, ⟨e, e*(e-1)⟩⟩

theorem monomialAtOne_add (a b : Int) :
    monomialAtOne (a+b) = monomialAtOne a * monomialAtOne b := by
  apply jet_ext <;> apply jet_ext
  · rfl
  · change a+b = 1*b+a*1
    omega
  · change a+b = 1*b+a*1
    omega
  · change (a+b)*(a+b-1) = (1*(b*(b-1))+a*b)+(a*b+(a*(a-1))*1)
    grind

theorem trace_power_divisibility (indices : List ι) (A : SqMatrix ι SecondJet) (n : Nat) :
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

end Jones.MatrixTraceDerivatives
