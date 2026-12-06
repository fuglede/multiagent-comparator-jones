import Proofs.FourStrandSquaredSevenEliminantSigns

/-! Quadratic arithmetic for equal first and fourth single squares. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind IntegerSignPolynomial

/-- Linear coefficient of the area-reduced quadratic in the third exponent. -/
def fiveLongFirstFourthSameLinear [Mul K] [Add K] [Sub K] (k : Int → K) (e f z : K) :=
  k 12*e*f+k 18-k 12*z

/-- Constant coefficient of the area-reduced quadratic in the third exponent. -/
def fiveLongFirstFourthSameConstant [Mul K] [Add K] [Sub K] (k : Int → K) (e f z : K) :=
  (f-k 1)*(e+k 1)*(k 4*e*f+k 4*e+k 15-k 6*z)

/-- With both single-square exponents normalized to one, area
elimination factors the second derivative into a product and a quadratic. -/
theorem fiveLongFirstFourthSameTransform (c e f z : Int) :
    let x := e+2
    let h := x*f
    forwardSevenSecondCore id 1 (-(1+c+h)) c 1 x f z =
      h*(12*c*c+fiveLongFirstFourthSameLinear id e f z*c+fiveLongFirstFourthSameConstant id e f z) := by
  simp only [forwardSevenSecondCore,fiveLongFirstFourthSameLinear,fiveLongFirstFourthSameConstant,id_eq]
  grind only

private def margin [Mul K] [Add K] [Sub K] (k : Int → K) (e f z : K) :=
  let L := fiveLongFirstFourthSameLinear k e f z
  k 48*fiveLongFirstFourthSameConstant k e f z-L*L

private def ray (base : Int) (index : Nat) : IntegerSignPolynomial :=
  if base < 0 then const base-var index else const base+var index

private def residual (base value : Int) : Int :=
  if base < 0 then base-value else value-base

private def onRay (base value : Int) : Prop :=
  if base < 0 then value ≤ base else base ≤ value

private theorem residual_nonneg (base value : Int) (bound : onRay base value) :
    0 ≤ residual base value := by
  unfold onRay at bound
  unfold residual
  split <;> simp_all <;> omega

private theorem ray_eval (u : Nat → Int) (base value : Int) (index : Nat)
    (atIndex : u index=residual base value) : (ray base index).eval u=value := by
  by_cases negative : base < 0 <;> simp [ray,residual,negative,atIndex] <;> omega

private def marginRay (e f z : Int) : IntegerSignPolynomial :=
  margin const (ray e 0) (ray f 1) (const z)

private def excludedRays : List (Int × Int) :=
  [(-5,-3),(-8,3),(-5,6),(1,3),(1,-6),(2,-4),(4,-3),(3,-4)]

set_option maxHeartbeats 850000 in
private theorem excludedRays_checked (z : Int) (difference : z=0 ∨ z=1) :
    excludedRays.all (fun (e,f) => (marginRay e f z).positive) = true := by
  rcases difference with rfl | rfl <;> decide +kernel

private theorem no_root_on_ray (e₀ f₀ e f z c : Int)
    (tested : (e₀,f₀) ∈ excludedRays) (eBound : onRay e₀ e) (fBound : onRay f₀ f)
    (difference : z=0 ∨ z=1)
    (root : 12*c*c+fiveLongFirstFourthSameLinear id e f z*c+fiveLongFirstFourthSameConstant id e f z=0) :
    False := by
  let u := fun i : Nat => if i=0 then residual e₀ e else residual f₀ f
  have nonneg (i : Nat) : 0 ≤ u i := by
    unfold u
    split
    · exact residual_nonneg _ _ eBound
    · exact residual_nonneg _ _ fBound
  have evalE := ray_eval u e₀ e 0 rfl
  have evalF := ray_eval u f₀ f 1 rfl
  have value : (marginRay e₀ f₀ z).eval u = margin id e f z := by
    simp only [marginRay,margin,fiveLongFirstFourthSameLinear,fiveLongFirstFourthSameConstant,
      eval_add,eval_sub,eval_const,eval_mul,evalE,evalF,id_eq]
  have hit := List.all_eq_true.mp (excludedRays_checked z difference) _ tested
  have positive : 0 < margin id e f z := value ▸ eval_pos_of_positive u nonneg _ hit
  let L := fiveLongFirstFourthSameLinear id e f z
  let T := fiveLongFirstFourthSameConstant id e f z
  let n := 24*c+L
  have squared : n*n+margin id e f z = 0 := by
    calc
      _ = 48*(12*c*c+L*c+T) := by
        change (24*c+L)*(24*c+L)+(48*T-L*L)=_
        grind only
      _ = 0 := by rw [root]; simp
  have nonnegative : 0 ≤ n*n := by simpa [Int.pow_succ] using Int.sq_nonneg n
  omega

/-- Parameter pairs left by the completed-square test outside the five special rows. -/
def fiveLongFirstFourthSameFinitePairs : List (Int × Int) :=
  [(1,-5),(1,-4),(1,-3),(2,-3),(3,-3),
   (-7,3),(-7,4),(-7,5),(-6,3),(-6,4),(-6,5),(-5,3),(-5,4),(-5,5)]

/-- A root either lies in a special row or has one of fourteen parameter pairs. -/
theorem fiveLongFirstFourthSame_finite_or_special (e f z c : Int)
    (fLong : f ≤ -3 ∨ 3 ≤ f) (difference : z=0 ∨ z=1)
    (root : 12*c*c+fiveLongFirstFourthSameLinear id e f z*c+fiveLongFirstFourthSameConstant id e f z=0) :
    (e,f) ∈ fiveLongFirstFourthSameFinitePairs ∨ (-4 ≤ e ∧ e ≤ 0) := by
  by_cases special : -4 ≤ e ∧ e ≤ 0
  · exact Or.inr special
  left
  by_cases lowE : e ≤ -5
  · rcases fLong with lowF | highF
    · exact False.elim (no_root_on_ray (-5) (-3) e f z c (by decide)
        (by simpa [onRay] using lowE) (by simpa [onRay] using lowF) difference root)
    · by_cases edgeE : e ≤ -8
      · exact False.elim (no_root_on_ray (-8) 3 e f z c (by decide)
          (by simpa [onRay] using edgeE) (by simpa [onRay] using highF) difference root)
      · by_cases edgeF : 6 ≤ f
        · exact False.elim (no_root_on_ray (-5) 6 e f z c (by decide)
            (by simpa [onRay] using lowE) (by simpa [onRay] using edgeF) difference root)
        · have eCases : e = -7 ∨ e = -6 ∨ e = -5 := by omega
          have fCases : f=3 ∨ f=4 ∨ f=5 := by omega
          rcases eCases with rfl | rfl | rfl <;> rcases fCases with rfl | rfl | rfl <;> decide
  · have highE : 1 ≤ e := by omega
    rcases fLong with lowF | highF
    · by_cases edgeF : f ≤ -6
      · exact False.elim (no_root_on_ray 1 (-6) e f z c (by decide)
          (by simpa [onRay] using highE) (by simpa [onRay] using edgeF) difference root)
      · by_cases edgeE : 4 ≤ e
        · exact False.elim (no_root_on_ray 4 (-3) e f z c (by decide)
            (by simpa [onRay] using edgeE) (by simpa [onRay] using lowF) difference root)
        · have eCases : e=1 ∨ e=2 ∨ e=3 := by omega
          rcases eCases with rfl | rfl | rfl
          · have fCases : f= -5 ∨ f= -4 ∨ f= -3 := by omega
            rcases fCases with rfl | rfl | rfl <;> decide
          · by_cases low : f ≤ -4
            · exact False.elim (no_root_on_ray 2 (-4) 2 f z c (by decide)
                (by simp [onRay]) (by simpa [onRay] using low) difference root)
            · have equal : f= -3 := by omega
              subst f
              decide
          · by_cases low : f ≤ -4
            · exact False.elim (no_root_on_ray 3 (-4) 3 f z c (by decide)
                (by simp [onRay]) (by simpa [onRay] using low) difference root)
            · have equal : f= -3 := by omega
              subst f
              decide
    · exact False.elim (no_root_on_ray 1 3 e f z c (by decide)
        (by simpa [onRay] using highE) (by simpa [onRay] using highF) difference root)

end Jones.TL₄.FoldKernelTransfer
