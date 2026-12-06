import Proofs.FourStrandSquaredSevenThreeLongArea
import Proofs.FourStrandSquaredRunDerivatives
import Proofs.FourStrandSquaredSevenSecondCore
import Proofs.IntegerPolynomialDenominators

/-!
# The second Burau derivative on a seven-run parameter curve

On each parameter residue class the signed exponents are ordinary
integer polynomials. Specializing the polynomial Burau transfer gives
the scaled derivative at the original exponents. A unit Jones seed
therefore supplies an integer root of the trace derivative polynomial.
-/

namespace Jones.TL₄.FoldKernelTransfer
namespace ExponentQuadratic

/-- The signed exponent polynomial on a fixed residue class modulo `16*d`. -/
def residuePolynomial (p : ExponentQuadratic) (d r : Int) : HornerPolynomial :=
  ⟨[p.eval r / d, 16 * (2 * p.quadratic * r + p.linear), 256 * d * p.quadratic]⟩

/-- Substituting a point of the residue class and dividing by the original
positive denominator agrees with ordinary polynomial evaluation. -/
theorem eval_residuePolynomial (p : ExponentQuadratic) (d r k : Int) (hd : d ≠ 0) :
    HornerPolynomial.eval k (p.residuePolynomial d r) = p.eval (r + 16 * d * k) / d := by
  have expansion : p.eval (r + 16 * d * k) = p.eval r +
      ((256 * d * p.quadratic * k + 16 * (2 * p.quadratic * r + p.linear)) * k) * d := by
    unfold eval
    grind only
  rw [expansion, Int.add_mul_ediv_right _ _ hd, residuePolynomial, HornerPolynomial.eval_quadratic]
  omega

end ExponentQuadratic

private def forwardSeven {α : Type} (w : Fin 7 → α) : List (Bool × α) :=
  [(false,w 0), (true,w 1), (false,w 2), (true,w 3), (false,w 4), (true,w 5), (false,w 6)]

/-- The second derivative obstruction for a seven-run residue class.
The constant `6` subtracts the target scaled derivative `-6`. -/
def sevenSquaredDerivativePolynomial (numerator : Fin 7 → ExponentQuadratic) (d r : Int) :
    HornerPolynomial :=
  SecondTraceJet.traceSecond HornerPolynomial.const
    (forwardSeven fun h => (numerator h).residuePolynomial d r) + HornerPolynomial.const 6

/-- Every specialization computes the scaled second derivative plus six. -/
theorem eval_sevenSquaredDerivativePolynomial (numerator : Fin 7 → ExponentQuadratic) (d r k : Int)
    (hd : d ≠ 0) :
    HornerPolynomial.eval k (sevenSquaredDerivativePolynomial numerator d r) =
      signedSquaredRunSecondScaled (forwardSeven fun h => (numerator h).eval (r + 16 * d * k) / d) + 6 := by
  rw [sevenSquaredDerivativePolynomial, HornerPolynomial.eval_add, HornerPolynomial.eval_const,
    SecondTraceJet.map_traceSecond (HornerPolynomial.eval k) HornerPolynomial.const id
      (HornerPolynomial.eval_const k) (HornerPolynomial.eval_add k) (HornerPolynomial.eval_sub k)
      (HornerPolynomial.eval_mul k), signedSquaredRunSecondScaled_eq_transfer]
  simp [forwardSeven, ExponentQuadratic.eval_residuePolynomial, hd]

open scoped Rat

private theorem divInt_one (a : Int) : a /. 1 = (a : Rat) := by
  simpa only [DenominatorPolynomial.eval, DenominatorPolynomial.const, HornerPolynomial.eval_const, Int.pow_zero]
    using DenominatorPolynomial.eval_const 0 1 a

private def exponentPolynomial (p : ExponentQuadratic) : HornerPolynomial :=
  if p.quadratic = 0 then
    if p.linear = 0 then HornerPolynomial.const p.constant else ⟨[p.constant,p.linear]⟩
  else ⟨[p.constant,p.linear,p.quadratic]⟩

private theorem eval_exponentPolynomial (p : ExponentQuadratic) (t : Int) :
    (exponentPolynomial p).eval t = p.eval t := by
  by_cases a : p.quadratic = 0
  · by_cases b : p.linear = 0
    · simp [ExponentQuadratic.eval,exponentPolynomial,a,b]
    · have value : HornerPolynomial.eval t ⟨[p.constant,p.linear]⟩ = p.linear*t+p.constant := by
        change p.constant + t * (p.linear + t * 0) = _
        grind only
      simp [ExponentQuadratic.eval,exponentPolynomial,a,b,value]
  · simp [ExponentQuadratic.eval,exponentPolynomial,a]

/-- Substitute an integral area curve in the reduced seven-run quartic. -/
def sevenSquaredIntegralCorePolynomial (numerator : Fin 7 → ExponentQuadratic) (z : Int) : HornerPolynomial :=
  let w := fun h => exponentPolynomial (numerator h)
  forwardSevenSecondCore HornerPolynomial.const (w 0) (w 1) (w 2) (w 3)
    (w 0+w 2+w 4) (w 5) (HornerPolynomial.const z)

/-- Specialization of the integral quartic computes the reduced trace constraint. -/
theorem eval_sevenSquaredIntegralCorePolynomial (numerator : Fin 7 → ExponentQuadratic) (z t : Int) :
    HornerPolynomial.eval t (sevenSquaredIntegralCorePolynomial numerator z) =
      let w := fun h => (numerator h).eval t
      forwardSevenSecondCore id (w 0) (w 1) (w 2) (w 3) (w 0+w 2+w 4) (w 5) z := by
  simp only [sevenSquaredIntegralCorePolynomial,forwardSevenSecondCore,HornerPolynomial.eval_add,
    HornerPolynomial.eval_sub,HornerPolynomial.eval_mul,HornerPolynomial.eval_const,eval_exponentPolynomial,id_eq]

private def exponentFraction (p : ExponentQuadratic) (d : Int) : DenominatorPolynomial d :=
  if p.quadratic = 0 ∧ p.linear = 0 ∧ p.constant % d = 0 then
    DenominatorPolynomial.const d (p.constant / d)
  else ⟨exponentPolynomial p,1⟩

private theorem eval_exponentFraction (p : ExponentQuadratic) (d t : Int) (hd : d ≠ 0) :
    DenominatorPolynomial.eval t (exponentFraction p d) = p.eval t /. d := by
  unfold exponentFraction
  split
  · rename_i h
    obtain ⟨a,b,integral⟩ := h
    have dmul : p.constant = (p.constant / d) * d := by
      have := Int.emod_add_ediv_mul p.constant d
      rw [integral, Int.zero_add] at this
      exact this.symm
    calc
      _ = ((p.constant / d : Int) : Rat) := DenominatorPolynomial.eval_const _ _ _
      _ = (p.constant / d) /. 1 := (divInt_one _).symm
      _ = (p.constant / d) * d /. d := by
        simpa using (Rat.divInt_mul_right (n := p.constant / d) (d := 1) hd).symm
      _ = _ := by rw [← dmul]; simp [ExponentQuadratic.eval,a,b]
  · simp [DenominatorPolynomial.eval,eval_exponentPolynomial,Int.pow_one]

private def curveDerivativeFraction (numerator : Fin 7 → ExponentQuadratic) (d : Int) : DenominatorPolynomial d :=
  SecondTraceJet.traceSecond (DenominatorPolynomial.const d)
    (forwardSeven fun h => exponentFraction (numerator h) d) + DenominatorPolynomial.const d 6

/-- The numerator of the derivative obstruction as a polynomial in the
original curve parameter. Powers of a single denominator are cleared
over the entire curve. -/
def sevenSquaredCurveDerivativePolynomial (numerator : Fin 7 → ExponentQuadratic) (d : Int) :
    HornerPolynomial :=
  if d = 1 then
    SecondTraceJet.traceSecond HornerPolynomial.const (forwardSeven fun h => exponentPolynomial (numerator h)) +
      HornerPolynomial.const 6
  else (curveDerivativeFraction numerator d).numerator

private theorem forwardSeven_map (f : A → B) (w : Fin 7 → A) :
    (forwardSeven w).map (fun r => (r.1,f r.2)) = forwardSeven (fun h => f (w h)) := rfl

private def exponentOrConstant (p : ExponentQuadratic) : Int ⊕ HornerPolynomial :=
  if p.quadratic = 0 ∧ p.linear = 0 then .inl p.constant else .inr (exponentPolynomial p)

private theorem eval_exponentOrConstant (p : ExponentQuadratic) (t : Int) :
    (exponentOrConstant p).elim id (HornerPolynomial.eval t) = p.eval t := by
  by_cases fixed : p.quadratic = 0 ∧ p.linear = 0
  · simp [exponentOrConstant, fixed, ExponentQuadratic.eval]
  · simp [exponentOrConstant, fixed, eval_exponentPolynomial]

/-- The derivative polynomial on an integral curve, evaluated by
multiplying consecutive constant runs over the integers. -/
def sevenSquaredIntegralDerivativePolynomial (numerator : Fin 7 → ExponentQuadratic) : HornerPolynomial :=
  SecondTraceJet.traceSecondWithConstantBlocks HornerPolynomial.const
    (forwardSeven fun h => exponentOrConstant (numerator h)) + HornerPolynomial.const 6

/-- The constant-block polynomial agrees with the original derivative
polynomial at every integer parameter on a curve of denominator one. -/
theorem eval_sevenSquaredIntegralDerivativePolynomial (numerator : Fin 7 → ExponentQuadratic) (t : Int) :
    HornerPolynomial.eval t (sevenSquaredIntegralDerivativePolynomial numerator) =
      HornerPolynomial.eval t (sevenSquaredCurveDerivativePolynomial numerator 1) := by
  simp only [sevenSquaredIntegralDerivativePolynomial, sevenSquaredCurveDerivativePolynomial, ite_true,
    HornerPolynomial.eval_add, HornerPolynomial.eval_const]
  rw [SecondTraceJet.eval_traceSecondWithConstantBlocks (HornerPolynomial.eval t) HornerPolynomial.const
    (HornerPolynomial.eval_const t) (HornerPolynomial.eval_add t) (HornerPolynomial.eval_sub t)
    (HornerPolynomial.eval_mul t),
    SecondTraceJet.map_traceSecond (HornerPolynomial.eval t) HornerPolynomial.const id
      (HornerPolynomial.eval_const t) (HornerPolynomial.eval_add t) (HornerPolynomial.eval_sub t)
      (HornerPolynomial.eval_mul t), forwardSeven_map, forwardSeven_map]
  simp only [eval_exponentOrConstant, eval_exponentPolynomial]

/-- At every integral point of the curve, the numerator vanishes exactly
when the scaled derivative equals the unit-Jones target. -/
theorem eval_sevenSquaredCurveDerivativePolynomial_eq_zero_iff
    (numerator : Fin 7 → ExponentQuadratic) (d t : Int) (hd : d ≠ 0) (w : Fin 7 → Int)
    (exponents : ∀ h, (numerator h).eval t = d*w h) :
    HornerPolynomial.eval t (sevenSquaredCurveDerivativePolynomial numerator d) = 0 ↔
      signedSquaredRunSecondScaled (forwardSeven w) = -6 := by
  unfold sevenSquaredCurveDerivativePolynomial
  split
  · rename_i dOne
    have value (h : Fin 7) : HornerPolynomial.eval t (exponentPolynomial (numerator h)) = w h := by
      rw [eval_exponentPolynomial,exponents h,dOne,Int.one_mul]
    rw [HornerPolynomial.eval_add,HornerPolynomial.eval_const,
      SecondTraceJet.map_traceSecond (HornerPolynomial.eval t) HornerPolynomial.const id
        (HornerPolynomial.eval_const t) (HornerPolynomial.eval_add t) (HornerPolynomial.eval_sub t)
        (HornerPolynomial.eval_mul t), forwardSeven_map]
    simp only [value, ← signedSquaredRunSecondScaled_eq_transfer]
    change signedSquaredRunSecondScaled (forwardSeven w) + 6 = 0 ↔ _
    omega
  · rw [← DenominatorPolynomial.eval_eq_zero_iff t _ hd,
      curveDerivativeFraction, DenominatorPolynomial.eval_add t _ _ hd, DenominatorPolynomial.eval_const,
      SecondTraceJet.map_traceSecond (DenominatorPolynomial.eval t) (DenominatorPolynomial.const d)
        (fun a : Int => (a : Rat)) (DenominatorPolynomial.eval_const t d)
        (fun a b => DenominatorPolynomial.eval_add t a b hd) (fun a b => DenominatorPolynomial.eval_sub t a b hd)
        (DenominatorPolynomial.eval_mul t), forwardSeven_map]
    have exactExponent (h : Fin 7) : DenominatorPolynomial.eval t (exponentFraction (numerator h) d) = (w h : Rat) := by
      rw [eval_exponentFraction _ _ _ hd, exponents h]
      simpa [divInt_one] using (Rat.divInt_mul_left (n := w h) (d := 1) hd)
    simp only [exactExponent]
    have mapInt := SecondTraceJet.map_traceSecond (fun a : Int => (a : Rat)) id (fun a : Int => (a : Rat))
      (fun _ => rfl) Rat.intCast_add Rat.intCast_sub Rat.intCast_mul (forwardSeven w)
    rw [forwardSeven_map, ← signedSquaredRunSecondScaled_eq_transfer] at mapInt
    rw [← mapInt]
    change ((signedSquaredRunSecondScaled (forwardSeven w) : Rat) + ((6 : Int) : Rat) = 0) ↔ _
    rw [← Rat.intCast_add, Rat.intCast_eq_zero_iff]
    omega

/-- The residue polynomial and the whole-curve numerator have the same
roots at integral exponents. -/
theorem sevenSquaredCurveDerivativePolynomial_root_of_residue
    (numerator : Fin 7 → ExponentQuadratic) (d r q : Int) (hd : d ≠ 0)
    (integral : ∀ h, (numerator h).eval (r + 16*d*q) % d = 0)
    (root : HornerPolynomial.eval q (sevenSquaredDerivativePolynomial numerator d r) = 0) :
    HornerPolynomial.eval (r + 16*d*q) (sevenSquaredCurveDerivativePolynomial numerator d) = 0 := by
  let t := r + 16*d*q
  let w (h : Fin 7) := (numerator h).eval t / d
  have actual (h : Fin 7) : (numerator h).eval t = d*w h := by
    have div := (Int.emod_add_ediv_mul ((numerator h).eval t) d).symm
    rwa [Int.mul_comm, integral h, Int.zero_add] at div
  apply (eval_sevenSquaredCurveDerivativePolynomial_eq_zero_iff numerator d t hd w actual).mpr
  rw [eval_sevenSquaredDerivativePolynomial _ _ _ _ hd] at root
  change signedSquaredRunSecondScaled (forwardSeven w) + 6 = 0 at root
  omega

private theorem parameter_shift (d t r : Int) (same : t % (16*d) = r % (16*d)) :
    t = r + 16*d*(t/(16*d) - r/(16*d)) := by
  have tSplit := Int.emod_add_ediv_mul t (16*d)
  have rSplit := Int.emod_add_ediv_mul r (16*d)
  rw [same] at tSplit
  grind only

/-- A seed with unit Jones gives a root on a residue class whose bounded
representative passes the modular trace tests and the capped degree tests. -/
theorem sevenSquaredDerivativePolynomial_root_of_unitJones_at_difference
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let w := sevenSquaredSignedExponents a b c d e f g
    let p := sevenSquaredThreeTemplate i j k w
    let z := w 0-w 1+w 2-w 3+w 4-w 5+w 6
    z ∈ ([0,1] : List Int) ∧ ∃ curve ∈ sevenSquaredThreeCurves i j k p z, ∃ r q : Int,
      let B := sevenSquaredThreeParameterBound i j k p z curve
      let numerator := sevenSquaredThreeNumerator i j k p z curve
      let d := curve.denominator
      0 < d ∧ -B ≤ r ∧ r ≤ B ∧
      sevenSquaredNecessaryTests (fun h => (numerator h).eval r / d) = true ∧
      (∀ h, (numerator h).eval r % d = 0 ∧
        capSquaredExponent 3 (w h) = capSquaredExponent 3 ((numerator h).eval r / d) ∧
        (numerator h).eval (r + 16*d*q) / d = w h) ∧
      HornerPolynomial.eval q (sevenSquaredDerivativePolynomial numerator d r) = 0 := by
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  let z := w 0-w 1+w 2-w 3+w 4-w 5+w 6
  obtain ⟨area, difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have nonzero : ∀ h, w h ≠ 0 := by
    simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨a.signedCopies_ne_zero (positive _ (by simp)), b.signedCopies_ne_zero (positive _ (by simp)),
      c.signedCopies_ne_zero (positive _ (by simp)), d.signedCopies_ne_zero (positive _ (by simp)),
      e.signedCopies_ne_zero (positive _ (by simp)), f.signedCopies_ne_zero (positive _ (by simp)),
      g.signedCopies_ne_zero (positive _ (by simp)), trivial⟩
  have zMem : z ∈ ([0,1] : List Int) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    let alt := a.signedCopies-b.signedCopies+c.signedCopies-d.signedCopies+e.signedCopies-f.signedCopies+g.signedCopies
    change alt=0 ∨ alt=1
    dsimp only [alt]
    omega
  obtain ⟨curve, mem, t, r, posD, lo, hi, same, matched⟩ :=
    sevenSquaredThreeCurves_cover i j k ij jk w nonzero area
  let q := t/(16*curve.denominator) - r/(16*curve.denominator)
  let numerator := sevenSquaredThreeNumerator i j k p z curve
  have nzD : curve.denominator ≠ 0 := by omega
  have exponents (h : Fin 7) : (numerator h).eval t / curve.denominator = w h := by
    rw [show (numerator h).eval t = curve.denominator * w h from (matched h).1,
      Int.mul_ediv_cancel_left _ nzD]
  have shift : t = r + 16*curve.denominator*q := parameter_shift _ t r same
  refine ⟨zMem,curve,mem,r,q,posD,lo,hi,?_,?_,?_⟩
  · rw [← sevenSquaredNecessaryTests_congr (w := w) (fun h => (matched h).2.2.1) (fun h => (matched h).2.2.2)]
    exact sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w rfl ha hb hc hd he hf hg positive factor unit
  · intro h
    exact ⟨(matched h).2.1,(matched h).2.2.2,shift ▸ exponents h⟩
  · rw [eval_sevenSquaredDerivativePolynomial _ _ _ _ nzD, ← shift]
    change signedSquaredRunSecondScaled (forwardSeven fun h => (numerator h).eval t / curve.denominator) + 6 = 0
    rw [funext exponents]
    have derivative := signedSquaredRunSecondScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
    simp only [List.map_cons, List.map_nil, ha,hb,hc,hd,he,hf,hg] at derivative
    change signedSquaredRunSecondScaled (forwardSeven w) = -6 at derivative
    rw [derivative]
    omega

/-- The derivative root can also be stated with the difference existentially quantified. -/
theorem sevenSquaredDerivativePolynomial_root_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let w := sevenSquaredSignedExponents a b c d e f g
    let p := sevenSquaredThreeTemplate i j k w
    ∃ z ∈ ([0,1] : List Int), ∃ curve ∈ sevenSquaredThreeCurves i j k p z, ∃ r q : Int,
      let B := sevenSquaredThreeParameterBound i j k p z curve
      let numerator := sevenSquaredThreeNumerator i j k p z curve
      let d := curve.denominator
      0 < d ∧ -B ≤ r ∧ r ≤ B ∧
      sevenSquaredNecessaryTests (fun h => (numerator h).eval r / d) = true ∧
      (∀ h, (numerator h).eval r % d = 0 ∧
        capSquaredExponent 3 (w h) = capSquaredExponent 3 ((numerator h).eval r / d) ∧
        (numerator h).eval (r + 16*d*q) / d = w h) ∧
      HornerPolynomial.eval q (sevenSquaredDerivativePolynomial numerator d r) = 0 := by
  obtain ⟨mem,witness⟩ := sevenSquaredDerivativePolynomial_root_of_unitJones_at_difference
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk factor unit
  exact ⟨_,mem,witness⟩

end Jones.TL₄.FoldKernelTransfer
