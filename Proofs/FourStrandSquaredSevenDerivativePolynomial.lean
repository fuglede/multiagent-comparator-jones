import Proofs.FourStrandSquaredSevenThreeLongArea
import Proofs.FourStrandSquaredRunDerivatives
import Proofs.IntegerPolynomialHorner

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

private theorem parameter_shift (d t r : Int) (same : t % (16*d) = r % (16*d)) :
    t = r + 16*d*(t/(16*d) - r/(16*d)) := by
  have tSplit := Int.emod_add_ediv_mul t (16*d)
  have rSplit := Int.emod_add_ediv_mul r (16*d)
  rw [same] at tSplit
  grind only

/-- A seed with unit Jones gives a root on a residue class whose bounded
representative passes the modular trace tests and the capped degree tests. -/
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
  refine ⟨z,zMem,curve,mem,r,q,posD,lo,hi,?_,?_,?_⟩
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

end Jones.TL₄.FoldKernelTransfer
