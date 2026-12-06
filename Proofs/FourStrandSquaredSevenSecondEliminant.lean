import Proofs.FourStrandSquaredSevenSecondCore

/-! Eliminate one exponent sum from the seven-run derivative obstruction. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- Eliminate the sum of the first three first-generator exponents from
the seven-run second-derivative constraint using the ordered-pair area.
With the alternating difference held fixed, the resulting polynomial
uses only the first four and the sixth signed exponents. -/
def forwardSevenSecondEliminant [Add K] [Sub K] [Mul K] (k : Int → K)
    (a b c d f z : K) : K :=
  let p := a+c
  let areaPrefix := a*b+p*d
  let difference := a*a*b+p*p*d-a*b*b-k 2*a*b*d-p*d*d
  let cubes := a*b*(a*a+b*b)+p*d*(p*p+d*d)+k 3*a*b*d*(b+d)
  let quarticPart := k 4*(k 3*(areaPrefix*areaPrefix-a*b*c*d)-cubes)
  let slope := k 3-k 6*z
  f*f*(quarticPart+(k 12*f-slope)*difference+f*(slope-k 8*f)*areaPrefix) +
    (k 4*areaPrefix*areaPrefix-slope*areaPrefix*f)*areaPrefix

/-- Under zero area, the eliminated polynomial is the original quartic
multiplied by the square of the last second-generator exponent. -/
theorem forwardSevenSecondEliminant_eq_mul_core (a b c d x f z : Int)
    (area : a*b+(a+c)*d+x*f = 0) :
    forwardSevenSecondEliminant id a b c d f z =
      f*f*forwardSevenSecondCore id a b c d x f z := by
  let p := a*b+(a+c)*d
  let difference := a*a*b+(a+c)*(a+c)*d-a*b*b-2*a*b*d-(a+c)*d*d
  let cubes := a*b*(a*a+b*b)+(a+c)*d*((a+c)*(a+c)+d*d)+3*a*b*d*(b+d)
  let quarticPart := 4*(3*(p*p-a*b*c*d)-cubes)
  have rearrange (P Q R : Int) :
      f*f*(Q+(12*f-(3-6*z))*R+f*(3-6*z-8*f)*P)+(4*P*P-(3-6*z)*P*f)*P =
      f*f*(Q+(12*f+6*z-3)*R+(x*(3+4*x)+f*(3-8*f)-6*z*(x+f))*P) +
        (P+x*f)*(4*(P-x*f)-(3-6*z)*f)*P := by
    grind only
  have identity : forwardSevenSecondEliminant id a b c d f z =
      f*f*forwardSevenSecondCore id a b c d x f z +
        (p+x*f)*(4*(p-x*f)-(3-6*z)*f)*p :=
    rearrange p quarticPart difference
  rw [identity, show p+x*f = 0 from area]
  simp

/-- A unit-Jones normalized fifth power yields a zero of the eliminated
second-derivative polynomial in its five indicated signed exponents. -/
theorem squared_first_seven_run_second_eliminant_zero
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
    forwardSevenSecondEliminant id a.signedCopies b.signedCopies c.signedCopies d.signedCopies f.signedCopies z = 0 := by
  dsimp only
  have ⟨area,_⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  rw [forwardSevenSecondEliminant_eq_mul_core _ _ _ _ _ _ _ area,core,Int.mul_zero]

end Jones.TL₄.FoldKernelTransfer
