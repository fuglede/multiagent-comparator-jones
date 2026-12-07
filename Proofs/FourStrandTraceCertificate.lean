import Proofs.FourStrandFoldedParameterInverse
import Proofs.SparseGeometricEvaluation
import Proofs.BarNatanMarkovFiltration
import Proofs.KhovanovAdequacy

/-!
# A four-strand trace certificate at one fixed parameter

The five hook polynomials construct a four-term Laurent window.
The verified Jones trace formula supplies its specializations.
-/

namespace Jones.TL₄

open GeometricEvaluation

private inductive Shape where
  | four | threeOne | twoTwo | twoOneOne | allOne

private def hookCoefficients (a b c : Int) (hooks : List Int) (i : Fin 4) : Rat :=
  let unit := (4 - (1:Rat)/4) / ((hooks.map fun h => (4 : Rat)^h - (4 : Rat)^(-h)).prod)
  let p := (4 : Rat)^a
  let q := (4 : Rat)^b
  let r := (4 : Rat)^c
  let p' := -(4 : Rat)^(-a)
  let q' := -(4 : Rat)^(-b)
  let r' := -(4 : Rat)^(-c)
  unit * (if i.val = 0 then p'*q'*r'
    else if i.val = 1 then p*q'*r' + p'*q*r' + p'*q'*r
    else if i.val = 2 then p*q*r' + p*q'*r + p'*q*r
    else p*q*r)

private def shapeCoefficients : Shape → Fin 4 → Rat
  | .four => hookCoefficients 1 2 3 [4,3,2,1]
  | .threeOne => hookCoefficients 1 2 (-1) [4,2,1,1]
  | .twoTwo => hookCoefficients 1 (-1) 0 [3,2,2,1]
  | .twoOneOne => hookCoefficients 1 (-1) (-2) [4,1,2,1]
  | .allOne => hookCoefficients (-1) (-2) (-3) [4,3,2,1]

private def shapeValue (s : Shape) (x : Rat) : Rat :=
  Evaluation.horner x [shapeCoefficients s 0,shapeCoefficients s 1,
    shapeCoefficients s 2,shapeCoefficients s 3]

private def traceCoefficients (w : BraidWord 3) (i : Fin 4) : Rat :=
  (4 : Rat)^writhe w *
    (shapeCoefficients .four i +
      standardBurauTrace (1/16 : Rat) 16 w * shapeCoefficients .threeOne i +
      foldedBurauTrace (1/16 : Rat) 16 w * shapeCoefficients .twoTwo i) +
  (-1/4 : Rat)^writhe w *
    (standardBurauTrace (16 : Rat) (1/16) w * shapeCoefficients .twoOneOne i +
      shapeCoefficients .allOne i)

private def lowDegree (w : BraidWord 3) : Int := (-writhe w-3)/2

private def windowEntry (w : BraidWord 3) (e : Int) : Rat :=
  traceCoefficients w (Fin.ofNat 4 ((e-lowDegree w).toNat))

/-- The explicit four-term trace expression in the variable `X = A²`.
The hook coefficients use the fixed rational parameter `q = 4`. -/
def traceWindow (w : BraidWord 3) (x : Rat) : Rat :=
  evaluateFourWindow (lowDegree w) (windowEntry w) x

private theorem windowEntry_offset (w : BraidWord 3) (i : Fin 4) :
    windowEntry w (lowDegree w+i.val) = traceCoefficients w i := by
  unfold windowEntry
  congr 1
  apply Fin.ext
  rw [show lowDegree w + (i.val : Int) - lowDegree w = i.val by omega]
  simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]

private theorem traceWindow_expansion (w : BraidWord 3) (x : Rat) :
    traceWindow w x = x^lowDegree w *
      ((4 : Rat)^writhe w *
        (shapeValue .four x +
          standardBurauTrace (1/16 : Rat) 16 w * shapeValue .threeOne x +
          foldedBurauTrace (1/16 : Rat) 16 w * shapeValue .twoTwo x) +
      (-1/4 : Rat)^writhe w *
        (standardBurauTrace (16 : Rat) (1/16) w * shapeValue .twoOneOne x +
          shapeValue .allOne x)) := by
  change x^lowDegree w * Evaluation.horner x
    [windowEntry w (lowDegree w),windowEntry w (lowDegree w+1),
      windowEntry w (lowDegree w+2),windowEntry w (lowDegree w+3)] = _
  have zero : windowEntry w (lowDegree w) = traceCoefficients w 0 := by
    simpa using windowEntry_offset w 0
  have one : windowEntry w (lowDegree w+1) = traceCoefficients w 1 := windowEntry_offset w 1
  have two : windowEntry w (lowDegree w+2) = traceCoefficients w 2 := windowEntry_offset w 2
  have three : windowEntry w (lowDegree w+3) = traceCoefficients w 3 := windowEntry_offset w 3
  rw [zero,one,two,three]
  simp only [traceCoefficients,shapeValue,Evaluation.horner]
  grind

private theorem dimensionsAtPositiveOne :
    shapeValue .four 16 = 64 ∧ shapeValue .threeOne 16 = 0 ∧ shapeValue .twoTwo 16 = 0 ∧
      shapeValue .twoOneOne 16 = 0 ∧ shapeValue .allOne 16 = 0 := by decide +kernel

private theorem dimensionsAtNegativeOne :
    shapeValue .four (1/16) = 0 ∧ shapeValue .threeOne (1/16) = 0 ∧
      shapeValue .twoTwo (1/16) = 0 ∧ shapeValue .twoOneOne (1/16) = 0 ∧
      shapeValue .allOne (1/16) = -1/64 := by decide +kernel

private def d : Rat := -17/4

private def bracketRankOne : Rat := d^4 - 3*d^2 + 1
private def bracketRankThree : Rat := d^2 - 1

private theorem dimensionsAtPositiveTwo :
    shapeValue .four 256 = 4096 * (bracketRankOne / (-d)) ∧
      shapeValue .threeOne 256 = 4096 * (bracketRankThree / (-d)) ∧
      shapeValue .twoTwo 256 = 4096 * (1 / (-d)) ∧
      shapeValue .twoOneOne 256 = 0 ∧ shapeValue .allOne 256 = 0 := by decide +kernel

private theorem dimensionsAtNegativeTwo :
    shapeValue .four (1/256) = 0 ∧ shapeValue .threeOne (1/256) = 0 ∧
      shapeValue .twoTwo (1/256) = (-1/4096) * (1 / (-d)) ∧
      shapeValue .twoOneOne (1/256) = (-1/4096) * (bracketRankThree / (-d)) ∧
      shapeValue .allOne (1/256) = (-1/4096) * (bracketRankOne / (-d)) := by decide +kernel

private theorem writhe_odd (w : BraidWord 3) (knot : IsKnot ⟨3,w⟩) : writhe w % 2 = 1 := by
  have parity := Khovanov.Adequacy.quantumParity_knot ⟨3,w⟩ knot
  rw [Khovanov.Adequacy.quantumParity_writhe_gaps] at parity
  change (writhe w + 3) % 2 = 0 at parity
  omega

private theorem normalized_factor (w : BraidWord 3) (odd : writhe w % 2 = 1)
    {a : Rat} (nonzero : a ≠ 0) : (a^(2:Int))^lowDegree w * a^(3:Int) = a^(-writhe w) := by
  rw [zpow_mul_exp nonzero, ← Rat.zpow_add nonzero]
  congr 1
  unfold lowDegree
  omega

private theorem square_factor (a : Rat) (nonzero : a ≠ 0) (n : Int) :
    (a^(2:Int))^(-n) * a^n = a^(-n) := by
  rw [zpow_mul_exp nonzero, ← Rat.zpow_add nonzero]
  congr 1
  omega

private theorem multiply_power (a b : Rat) (n : Int) : (a*b)^n = a^n*b^n := by
  cases n with
  | ofNat k => exact Lean.Grind.CommSemiring.mul_pow a b k
  | negSucc k =>
    simp only [Int.negSucc_eq, Rat.zpow_neg, ← Int.natCast_succ, Rat.zpow_natCast,
      Lean.Grind.CommSemiring.mul_pow,Rat.inv_mul_rev]
    exact Rat.mul_comm ..

private theorem one_power (n : Int) : (1:Rat)^n = 1 := by
  cases n with
  | ofNat k => exact Lean.Grind.Semiring.one_pow k
  | negSucc k =>
    simp only [Int.negSucc_eq, Rat.zpow_neg, ← Int.natCast_succ, Rat.zpow_natCast,
      Lean.Grind.Semiring.one_pow]
    decide +kernel

private theorem odd_negative_power (a : Rat) (nonzero : a ≠ 0) (n : Int) (odd : n % 2 = 1) :
    (-a)^n = -a^n := by
  have expand (u : Rat) (hu : u ≠ 0) : u^n = (u^(2:Int))^(n/2) * u := by
    rw [zpow_mul_exp hu, ← Rat.zpow_add_one hu]
    congr 1
    omega
  have square : (-a)^(2:Int) = a^(2:Int) := by
    change (-a)^(2:Nat) = a^(2:Nat)
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul]
    grind
  rw [expand (-a) (by grind),expand a nonzero,square]
  grind

private def weightedBlocks (w : BraidWord 3) (t ti : Rat) : Rat :=
  bracketRankOne + bracketRankThree * standardBurauTrace t ti w + foldedBurauTrace t ti w

private theorem normalized_jones_trace (w : BraidWord 3) (odd : writhe w % 2 = 1)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (a : Rat) (nonzero : a ≠ 0) (loop : loopValue a = d) :
    (a^(2:Int))^(-writhe w) * (weightedBlocks w (a^(-4:Int)) (a^(4:Int)) / (-d)) = 1 := by
  have trace := unitJones_trace_constraint a nonzero w unit
  rw [loop] at trace
  have evenPower : a^(-2*writhe w) = (a^(2:Int))^(-writhe w) := by
    rw [zpow_mul_exp nonzero]
    congr 1
    omega
  rw [evenPower] at trace
  unfold parity at trace
  have oddSign : ¬ writhe w % 2 = 0 := by omega
  simp only [oddSign,ite_false,Rat.intCast_neg,Rat.intCast_one] at trace
  change d = (-1 : Rat) * (a^(2:Int))^(-writhe w) *
    weightedBlocks w (a^(-4:Int)) (a^(4:Int)) at trace
  have nonzeroD : -d ≠ 0 := by decide +kernel
  rw [Rat.div_def]
  grind

private theorem positive_normalization (w : BraidWord 3) (odd : writhe w % 2 = 1) :
    traceWindow w 16 = 1 := by
  obtain ⟨h4,h31,h22,h211,h1111⟩ := dimensionsAtPositiveOne
  have frame := normalized_factor w odd (a := 4) (by decide)
  change (16:Rat)^lowDegree w * 64 = (4:Rat)^(-writhe w) at frame
  rw [traceWindow_expansion,h4,h31,h22,h211,h1111]
  have eq : (16 : Rat)^lowDegree w *
      ((4:Rat)^writhe w * (64 + standardBurauTrace (1/16:Rat) 16 w*0 + foldedBurauTrace (1/16:Rat) 16 w*0) +
        (-1/4:Rat)^writhe w * (standardBurauTrace (16:Rat) (1/16) w*0 + 0)) =
      (4:Rat)^(-writhe w)*(4:Rat)^writhe w := by grind
  rw [eq,← Rat.zpow_add (by decide : (4:Rat) ≠ 0),
    show -writhe w + writhe w = 0 by omega,Rat.zpow_zero]

private theorem negative_normalization (w : BraidWord 3) (odd : writhe w % 2 = 1) :
    traceWindow w (1/16) = 1 := by
  obtain ⟨h4,h31,h22,h211,h1111⟩ := dimensionsAtNegativeOne
  have frame := normalized_factor w odd (a := 1/4) (by decide +kernel)
  rw [show (1/4:Rat)^(2:Int) = 1/16 by decide +kernel,
    show (1/4:Rat)^(3:Int) = 1/64 by decide +kernel] at frame
  have neg := odd_negative_power (1/4) (by decide +kernel) (writhe w) odd
  rw [traceWindow_expansion,h4,h31,h22,h211,h1111]
  have reduction : (-1/4:Rat)^writhe w = -((1/4:Rat)^writhe w) := by
    rw [show (-1/4:Rat) = -(1/4:Rat) by decide +kernel, neg]
  rw [reduction]
  have eq : (1/16 : Rat)^lowDegree w *
      ((4:Rat)^writhe w * (0 + standardBurauTrace (1/16:Rat) 16 w*0 + foldedBurauTrace (1/16:Rat) 16 w*0) +
        -((1/4:Rat)^writhe w) * (standardBurauTrace (16:Rat) (1/16) w*0 + -1/64)) =
      (1/4:Rat)^(-writhe w)*(1/4:Rat)^writhe w := by grind
  rw [eq,← Rat.zpow_add (by decide +kernel : (1/4:Rat) ≠ 0),
    show -writhe w + writhe w = 0 by omega,Rat.zpow_zero]

private theorem positive_jones_specialization (w : BraidWord 3) (odd : writhe w % 2 = 1)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : traceWindow w 256 = 1 := by
  obtain ⟨h4,h31,h22,h211,h1111⟩ := dimensionsAtPositiveTwo
  have frame := normalized_factor w odd (a := 16) (by decide)
  change (256:Rat)^lowDegree w * 4096 = (16:Rat)^(-writhe w) at frame
  have factor := square_factor 4 (by decide) (writhe w)
  change (16:Rat)^(-writhe w) * (4:Rat)^writhe w = (4:Rat)^(-writhe w) at factor
  have value := normalized_jones_trace w odd unit 2 (by decide) (by decide +kernel)
  rw [show (2:Rat)^(2:Int) = 4 by decide +kernel,
    show (2:Rat)^(-4:Int) = 1/16 by decide +kernel,
    show (2:Rat)^(4:Int) = 16 by decide +kernel] at value
  rw [traceWindow_expansion,h4,h31,h22,h211,h1111]
  unfold weightedBlocks at value
  simp only [Rat.div_def]
  simp only [Rat.div_def] at value
  grind

private theorem negative_jones_specialization (w : BraidWord 3) (odd : writhe w % 2 = 1)
    (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) : traceWindow w (1/256) = 1 := by
  obtain ⟨h4,h31,h22,h211,h1111⟩ := dimensionsAtNegativeTwo
  have frame := normalized_factor w odd (a := 1/16) (by decide +kernel)
  rw [show (1/16:Rat)^(2:Int) = 1/256 by decide +kernel,
    show (1/16:Rat)^(3:Int) = 1/4096 by decide +kernel] at frame
  have factor := square_factor (1/4) (by decide +kernel) (writhe w)
  rw [show (1/4:Rat)^(2:Int) = 1/16 by decide +kernel] at factor
  have value := normalized_jones_trace w odd unit (1/2) (by decide +kernel) (by decide +kernel)
  rw [show (1/2:Rat)^(2:Int) = 1/4 by decide +kernel,
    show (1/2:Rat)^(-4:Int) = 16 by decide +kernel,
    show (1/2:Rat)^(4:Int) = 1/16 by decide +kernel] at value
  have neg : (-1/4:Rat)^writhe w = -((1/4:Rat)^writhe w) := by
    rw [show (-1/4:Rat) = -(1/4:Rat) by decide +kernel,
      odd_negative_power _ (by decide +kernel) _ odd]
  have folded : (4:Rat)^writhe w * foldedBurauTrace (1/16:Rat) 16 w =
      (-1/4:Rat)^writhe w * foldedBurauTrace (16:Rat) (1/16) w := by
    rw [folded_trace_inverse_at_sixteen, ← Rat.mul_assoc, ← multiply_power,
      show (-1/4 : Rat)*(-16) = 4 by decide +kernel]
  rw [traceWindow_expansion,h4,h31,h22,h211,h1111]
  unfold weightedBlocks at value
  simp only [Rat.div_def] at value ⊢
  grind

private theorem dimensionsAtOne :
    shapeValue .four 1 = 64/4369 ∧ shapeValue .threeOne 1 = -64/4369 ∧
      shapeValue .twoTwo 1 = 0 ∧ shapeValue .twoOneOne 1 = 64/4369 ∧
      shapeValue .allOne 1 = -64/4369 := by decide +kernel

/-- The value at X = 1 of the explicitly checked four-strand trace window. -/
def traceCertificateValue (w : BraidWord 3) : Rat :=
  (64/4369 : Rat) *
    ((4:Rat)^writhe w * (1 - standardBurauTrace (1/16:Rat) 16 w) +
      (-1/4:Rat)^writhe w * (standardBurauTrace (16:Rat) (1/16) w - 1))

theorem traceCertificateValue_eq_window (w : BraidWord 3) :
    traceCertificateValue w = traceWindow w 1 := by
  obtain ⟨h4,h31,h22,h211,h1111⟩ := dimensionsAtOne
  rw [traceWindow_expansion,h4,h31,h22,h211,h1111,
    one_power,Rat.one_mul]
  unfold traceCertificateValue
  have minus : (-64/4369 : Rat) = -(64/4369) := by decide +kernel
  rw [minus]
  grind

/-- For a unit-Jones knot, the two inverse specializations determine
the trace certificate value from the writhe. -/
theorem traceCertificateValue_sub_one_of_unit (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    traceCertificateValue w - 1 =
      (-256/70161 : Rat) *
        (((4:Rat)^writhe w + (1/4:Rat)^writhe w) - 17/4) *
        (((4:Rat)^writhe w + (1/4:Rat)^writhe w) - 4097/64) := by
  have odd := writhe_odd w knot
  have small := normalized_jones_trace w odd unit 2 (by decide) (by decide +kernel)
  have large := normalized_jones_trace w odd unit (1/2) (by decide +kernel) (by decide +kernel)
  rw [show (2:Rat)^(2:Int) = 4 by decide +kernel,
    show (2:Rat)^(-4:Int) = 1/16 by decide +kernel,
    show (2:Rat)^(4:Int) = 16 by decide +kernel] at small
  rw [show (1/2:Rat)^(2:Int) = 1/4 by decide +kernel,
    show (1/2:Rat)^(-4:Int) = 16 by decide +kernel,
    show (1/2:Rat)^(4:Int) = 1/16 by decide +kernel] at large
  let a := (4 : Rat)^writhe w
  let b := (1/4 : Rat)^writhe w
  have reciprocal : a*b = 1 := by
    change (4:Rat)^writhe w * (1/4:Rat)^writhe w = 1
    rw [← multiply_power, show (4:Rat)*(1/4) = 1 by decide +kernel, one_power]
  have invA : (4:Rat)^(-writhe w) * a = 1 := by
    change (4:Rat)^(-writhe w) * (4:Rat)^writhe w = 1
    rw [← Rat.zpow_add (by decide : (4:Rat) ≠ 0),show -writhe w + writhe w = 0 by omega,
      Rat.zpow_zero]
  have invB : (1/4:Rat)^(-writhe w) * b = 1 := by
    change (1/4:Rat)^(-writhe w) * (1/4:Rat)^writhe w = 1
    rw [← Rat.zpow_add (by decide +kernel : (1/4:Rat) ≠ 0),
      show -writhe w + writhe w = 0 by omega,Rat.zpow_zero]
  have smallEquation : weightedBlocks w (1/16) 16 = -d*a := by
    rw [Rat.div_def] at small
    have clear := congrArg (fun x : Rat => x*a*(-d)) small
    have cancel := Rat.inv_mul_cancel (-d) (by decide +kernel)
    grind
  have largeEquation : weightedBlocks w 16 (1/16) = -d*b := by
    rw [Rat.div_def] at large
    have clear := congrArg (fun x : Rat => x*b*(-d)) large
    have cancel := Rat.inv_mul_cancel (-d) (by decide +kernel)
    grind
  have folded : b * foldedBurauTrace (16:Rat) (1/16) w =
      -(a * foldedBurauTrace (1/16:Rat) 16 w) := by
    rw [folded_trace_inverse_at_sixteen]
    have negPower : (-16:Rat)^writhe w = -((16:Rat)^writhe w) :=
      odd_negative_power 16 (by decide) (writhe w) odd
    rw [negPower]
    have equal : b * (16:Rat)^writhe w = a := by
      change (1/4:Rat)^writhe w * (16:Rat)^writhe w = (4:Rat)^writhe w
      rw [← multiply_power, show (1/4:Rat)*16 = 4 by decide +kernel]
    grind
  have neg : (-1/4:Rat)^writhe w = -b := by
    rw [show (-1/4:Rat) = -(1/4:Rat) by decide +kernel,
      odd_negative_power _ (by decide +kernel) _ odd]
  unfold traceCertificateValue
  rw [neg]
  change (64/4369 : Rat) *
    (a * (1 - standardBurauTrace (1/16:Rat) 16 w) +
      -b * (standardBurauTrace (16:Rat) (1/16) w - 1)) - 1 =
        (-256/70161 : Rat) * ((a+b)-17/4) * ((a+b)-4097/64)
  have combined : a*weightedBlocks w (1/16) 16 + b*weightedBlocks w 16 (1/16) =
      -d*(a*a+b*b) := by rw [smallEquation,largeEquation]; grind
  unfold weightedBlocks at combined
  have one : bracketRankOne = 69905/256 := by decide +kernel
  have three : bracketRankThree = 273/16 := by decide +kernel
  have dValue : d = -17/4 := rfl
  rw [one,three,dValue] at combined
  grind

/-- A unit-Jones four-strand knot inside the unknot writhe bound has
unit trace certificate value. -/
theorem traceCertificateValue_eq_one_of_unit_of_writhe_bound (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (lower : -3 ≤ writhe w) (upper : writhe w ≤ 3) : traceCertificateValue w = 1 := by
  have odd := writhe_odd w knot
  have factor := traceCertificateValue_sub_one_of_unit w knot unit
  have productZero :
      (-256/70161 : Rat) *
        (((4:Rat)^writhe w + (1/4:Rat)^writhe w) - 17/4) *
        (((4:Rat)^writhe w + (1/4:Rat)^writhe w) - 4097/64) = 0 := by
    generalize same : writhe w = n at lower upper odd ⊢
    have alternatives : n = -3 ∨ n = -1 ∨ n = 1 ∨ n = 3 := by omega
    rcases alternatives with rfl | rfl | rfl | rfl <;> decide +kernel
  rw [productZero] at factor
  grind

/-- The four normalization and Jones samples of the explicit trace
window are one for any four-strand knot with unit Jones polynomial. -/
theorem traceWindow_unit_specializations (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient) :
    ∀ k ∈ ([-4,-2,2,4] : List Int), traceWindow w ((4 : Rat)^k) = 1 := by
  intro k hk
  have odd := writhe_odd w knot
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show (4:Rat)^(-4:Int) = 1/256 by decide +kernel]
    exact negative_jones_specialization w odd unit
  · rw [show (4:Rat)^(-2:Int) = 1/16 by decide +kernel]
    exact negative_normalization w odd
  · exact positive_normalization w odd
  · exact positive_jones_specialization w odd unit

/-- Four-point interpolation makes the trace window unit throughout
the positive rational parameters when its exponent window contains zero. -/
theorem traceWindow_eq_one_of_unit_of_writhe_bound (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (lower : -3 ≤ writhe w) (upper : writhe w ≤ 3) {x : Rat} (positive : 0 < x) :
    traceWindow w x = 1 := by
  have window : -3 ≤ lowDegree w ∧ lowDegree w ≤ 0 := by
    unfold lowDegree
    omega
  exact evaluateFourWindow_eq_one_of_specializations _ window (windowEntry w)
    (q := 4) (by decide) (traceWindow_unit_specializations w knot unit) positive

/-- A unit-Jones four-strand knot with a nonunit trace certificate value
is a counterexample to Jones unknot detection. -/
theorem not_isUnknot_of_nonunit_trace_certificate (w : BraidWord 3)
    (knot : IsKnot ⟨3,w⟩) (unit : jonesCoefficient ⟨3,w⟩ = oneCoefficient)
    (different : traceCertificateValue w ≠ 1) : ¬ IsUnknot ⟨3,w⟩ := by
  intro trivial
  obtain ⟨lower,upper⟩ := Khovanov.Reduction.writhe_bounds_of_isUnknot trivial
  exact different ((traceCertificateValue_eq_window w).trans
    (traceWindow_eq_one_of_unit_of_writhe_bound w knot unit lower upper (by decide)))


end Jones.TL₄
