import Proofs.FourStrandEndPowers

/-!
Two exact integer equations for a knot with unit Jones polynomial represented
by g c^m h c^n. Neither the lengths of the three-strand pieces nor the signs
or sizes of the two exponents are restricted.
-/

namespace Jones.TL₄.EndPowers

open Lean.Grind MatrixTraceDerivatives Exchange
open MiddlePowers (coeff)
local notation "expRun" => MiddlePowers.exponent

private theorem jetValue_mul {K : Type} [CommRing K] (a b : FirstJet K) :
    (a*b).value = a.value*b.value := rfl
private theorem jetValue_sub {K : Type} [CommRing K] (a b : FirstJet K) :
    (a-b).value = a.value-b.value := rfl

private abbrev t := weight 1
private abbrev ti := weight (-1)

private def target (k : Int) := (1+t+t*t)*((1+t)*weight (-k))

private theorem target_jet (k : Int) :
    (target k).value.slope = -sign (-k) ∧
    (target k).slope.slope = (3-2*k)*(-sign (-k)) := by
  have a : 1+t+t*t = (⟨⟨1,1⟩,⟨1,3⟩⟩ : SecondJet) := by decide +kernel
  have b : 1+t = (⟨⟨0,-1⟩,⟨-1,-1⟩⟩ : SecondJet) := by decide +kernel
  unfold target
  rw [a,b]
  simp only [jetValue_mul, jetSlope_mul, jetSlope_add, jetValue_add, weight]
  grind only

set_option maxHeartbeats 600000 in
private theorem interpolate_jet (x y u p : SecondJet) (m n r e a b : Int)
    (hx : moments x m (m*(m-1))) (hy : moments y n (n*(n-1)))
    (hu : moments u r (e*(r+2)))
    (hp : p.value.value = 0 ∧ p.value.slope = a ∧ p.slope.value = a ∧
          p.slope.slope = (e+2)*a + 2*b) :
    let j := interpolate t ti x y u p
    let d := (m+n)*r-m*n*a
    j.value.slope = d ∧
      j.slope.slope = (e+(m+n)+2)*d + 2*((m+n)*e-(m*n+1)*r-m*n*b) := by
  obtain ⟨x₀,x₁,x₂⟩ := hx
  obtain ⟨y₀,y₁,y₂⟩ := hy
  obtain ⟨u₀,u₁,u₂⟩ := hu
  obtain ⟨p₀,p₁,p₂,p₃⟩ := hp
  have q : 1+t+t*t = (⟨⟨1,1⟩,⟨1,3⟩⟩ : SecondJet) := by decide +kernel
  have l : t+ti+2 = (⟨⟨0,0⟩,⟨0,-2⟩⟩ : SecondJet) := by decide +kernel
  have d : 1+t = (⟨⟨0,-1⟩,⟨-1,-1⟩⟩ : SecondJet) := by decide +kernel
  have neg : t = (⟨⟨-1,-1⟩,⟨-1,-1⟩⟩ : SecondJet) := by decide +kernel
  dsimp only [interpolate]
  rw [q,l,d,neg]
  simp only [jetValue_mul, jetValue_add, jetValue_sub, jetSlope_mul, jetSlope_add,
    jetSlope_sub, x₀, y₀, u₀, p₀, p₁, p₂, p₃]
  constructor <;> grind only

/-- Two derivatives of the full trace give the arithmetic in
notes/four-strand-twist-splits.md. The first is a Bézout identity. -/
theorem unitJones_equations (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,word g h m n⟩)
    (unit : jonesCoefficient ⟨3,word g h m n⟩ = oneCoefficient) :
    let M := expRun m + expRun n
    let D := expRun m * expRun n
    let R := integralTrace (g ++ h) - 2
    let w := writhe (word g h m n)
    M*R-D*pairA g h = epsilon w ∧
      M*(exponent g + exponent h)-(D+1)*R-D*pairB g h = -w*epsilon w := by
  have eq := unit_trace weight (by decide +kernel) weight_add _ knot unit
  let w := writhe (word g h m n)
  let k := (w+1)/2
  have par : 3-2*k = 2-w := by
    have := odd _ knot
    unfold k w
    omega
  have wt : w = exponent g + exponent h + (expRun m + expRun n) := writhe_word ..
  have inv : t*ti = 1 := by decide +kernel
  have ht := trace_factor t ti inv g h m n
  dsimp only at eq ht
  rw [eq] at ht
  have app : exponent (g ++ h) = exponent g + exponent h := by
    simp [exponent]
  have hu := trace_moments (g ++ h)
  rw [app] at hu
  have hu' : moments (t + ti + (block t ti (g ++ h)).trace)
      (integralTrace (g ++ h)-2)
      ((exponent g + exponent h)*(integralTrace (g ++ h)-2+2)) := by
    rw [Int.sub_add_cancel]
    exact hu
  obtain ⟨l,r⟩ := interpolate_jet _ _ _ _ _ _ _ _ _ _
    (MiddlePowers.coeff_moments m) (MiddlePowers.coeff_moments n) hu' (pairing_jet g h)
  obtain ⟨l',r'⟩ := target_jet k
  change target k = _ at ht
  rw [← ht, l'] at l
  rw [← ht, r', par, ← wt, ← l] at r
  change _ = -sign (-k) ∧ _ = -w*(-sign (-k))
  exact ⟨l.symm, by grind only⟩

private theorem eliminate (M D R a b e w : Int) (wt : w = e+M)
    (l : M*R-D*a = epsilon w) (r : M*e-(D+1)*R-D*b = -w*epsilon w) :
    cubic w M = D*(-((D+1)*a+M*b+epsilon w)) := by
  unfold cubic
  grind only

/-- This is the same cubic as for the two middle powers. Here each
intervening piece may itself contain arbitrarily many middle powers. -/
theorem unitJones_dvd (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,word g h m n⟩)
    (unit : jonesCoefficient ⟨3,word g h m n⟩ = oneCoefficient) :
    expRun m * expRun n ∣ cubic (writhe (word g h m n)) (expRun m + expRun n) := by
  obtain ⟨l,r⟩ := unitJones_equations g h m n knot unit
  exact ⟨_, eliminate _ _ _ _ _ _ _ (writhe_word g h m n) l r⟩

private theorem solve (M D R a b e w : Int) (wt : w = e+M)
    (l : M*R-D*a = epsilon w) (r : M*e-(D+1)*R-D*b = -w*epsilon w)
    (hs : w = 1 ∨ w = -1) (run : M^2 = 4*D+1) (nz : D ≠ 0) :
    ∃ z, a = 4*w+M*z ∧ R = w*M+D*z ∧ b = -4-w*M-(D+1)*z := by
  have eps : epsilon w = w := by rcases hs with rfl | rfl <;> decide +kernel
  have sq : w*w = 1 := by rcases hs with rfl | rfl <;> decide +kernel
  rw [eps] at l r
  rw [Int.neg_mul, sq] at r
  let z := M*a-4*R
  have hz : R = w*M+D*z := by unfold z; grind only
  refine ⟨z, ?_, hz, ?_⟩
  · unfold z
    grind only
  · apply Int.eq_of_mul_eq_mul_left nz
    grind only

/-- A single integral parameter determines all three trace quantities
for consecutive end exponents at writhe ±1. -/
theorem unitJones_consecutive (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,word g h m n⟩)
    (unit : jonesCoefficient ⟨3,word g h m n⟩ = oneCoefficient)
    (hs : writhe (word g h m n) = 1 ∨ writhe (word g h m n) = -1)
    (gap : expRun m = expRun n + 1 ∨ expRun n = expRun m + 1)
    (nz : expRun m * expRun n ≠ 0) :
    let M := expRun m + expRun n
    let D := expRun m * expRun n
    let w := writhe (word g h m n)
    ∃ z, pairA g h = 4*w+M*z ∧ integralTrace (g ++ h)-2 = w*M+D*z ∧
      pairB g h = -4-w*M-(D+1)*z := by
  obtain ⟨l,r⟩ := unitJones_equations g h m n knot unit
  apply solve _ _ _ _ _ _ _ (writhe_word g h m n) l r hs _ nz
  rcases gap with gap | gap <;> rw [gap] <;> grind only

/-- Eliminating the product trace from the square identity: an integral
square test on the individual pieces, valid for all writhe values. -/
theorem unitJones_square (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,word g h m n⟩)
    (unit : jonesCoefficient ⟨3,word g h m n⟩ = oneCoefficient) :
    let M := expRun m + expRun n
    let D := expRun m * expRun n
    let A := pairA g h
    let P := signedEntry g*signedEntry h
    let x := signedEntry h * diagonalDiff g - signedEntry g * diagonalDiff h
    M*x^2 = M*(A*(A+4*(signedEntry g+signedEntry h))) -
      4*P*(D*A+epsilon (writhe (word g h m n))) := by
  have l := (unitJones_equations g h m n knot unit).1
  dsimp only
  rw [trace_square]
  grind only

private theorem estimate (M D A P x w u : Int) (pos : 0 ≤ M) (same : 0 < A*P)
    (sq : M*x^2 = M*u-4*P*(D*A+epsilon w)) :
    4*(D-1)*(A*P) ≤ M*u := by
  have eps : epsilon w = 1 ∨ epsilon w = -1 := by
    unfold epsilon sign
    split <;> omega
  have aux : 0 ≤ P*(A+epsilon w) := by
    by_cases h : 0 < P
    · have a : 0 < A := by
        apply Classical.byContradiction
        intro hn
        have := Int.mul_le_mul_of_nonneg_right (show A ≤ 0 by omega) (Int.le_of_lt h)
        rw [Int.zero_mul] at this
        omega
      exact Int.mul_nonneg (by omega) (by omega)
    · have a : A < 0 := by
        apply Classical.byContradiction
        intro hn
        have := Int.mul_le_mul_of_nonneg_left (show P ≤ 0 by omega) (show 0 ≤ A by omega)
        rw [Int.mul_zero] at this
        omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have s := Int.mul_nonneg pos (Int.sq_nonneg x)
  have e : M*u = 4*(D-1)*(A*P)+M*x^2+4*(P*(A+epsilon w)) := by grind only
  omega

/-- Quantitative version of the sign test. A positive signed ratio forces
a lower bound depending on the product of the end exponents. -/
theorem unitJones_sign_bound (g h : BraidWord 2) (m n : List Sign)
    (knot : IsKnot ⟨3,word g h m n⟩)
    (unit : jonesCoefficient ⟨3,word g h m n⟩ = oneCoefficient)
    (pos : 0 ≤ expRun m + expRun n)
    (same : 0 < pairA g h*(signedEntry g*signedEntry h)) :
    let M := expRun m + expRun n
    let D := expRun m * expRun n
    let A := pairA g h
    4*(D-1)*(A*(signedEntry g*signedEntry h)) ≤
      M*(A*(A+4*(signedEntry g+signedEntry h))) :=
  estimate _ _ _ _ _ _ _ pos same (unitJones_square g h m n knot unit)

end Jones.TL₄.EndPowers
