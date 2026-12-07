import Proofs.FourStrandSquaredRunDerivatives
import Proofs.FourStrandSquaredSevenRuns

/-! A quartic second-derivative obstruction for seven alternating squared runs. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- The second-derivative constraint after using the area equation and
alternating difference. `x` is the sum of the first three first-generator
exponents and `z` is the alternating difference of all seven exponents. -/
def forwardSevenSecondCore [Add K] [Sub K] [Mul K] (k : Int → K) (a b c d x f z : K) : K :=
  let p := a+c
  let areaPrefix := a*b+p*d
  let difference := a*a*b+p*p*d-a*b*b-k 2*a*b*d-p*d*d
  let cubes := a*b*(a*a+b*b)+p*d*(p*p+d*d)+k 3*a*b*d*(b+d)
  k 4*(k 3*(areaPrefix*areaPrefix-a*b*c*d)-cubes) +
    (k 12*f+k 6*z-k 3)*difference +
    (x*(k 3+k 4*x)+f*(k 3-k 8*f)-k 6*z*(x+f))*areaPrefix

private def forwardSevenSecondArea (a b c d x f z : Int) : Int :=
  48*(-5-4*(a*b+(a+c)*d)-6*(x-f)-8*x*x+20*x*f-8*f*f+4*z+12*(x-f)*z-4*z*z)

private theorem vector_first (a b c : K) : (#v[a,b,c])[0] = a := rfl
private theorem vector_middle (a b c : K) : (#v[a,b,c])[1] = b := rfl
private theorem vector_last (a b c : K) : (#v[a,b,c])[2] = c := rfl

private theorem mulMatrix_get (A B : SecondTraceJet.Matrix Int) (i j : Nat) (hi : i < 3) (hj : j < 3) :
    (SecondTraceJet.mulMatrix A B)[i][j] =
      ((A[i][0].mul B[0][j]).add (A[i][1].mul B[1][j])).add (A[i][2].mul B[2][j]) := by
  simp [SecondTraceJet.mulMatrix]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2600000 in
private theorem forwardSevenSecond_identity (a b c d x f z : Int) :
    SecondTraceJet.traceSecond id [(false,a),(true,b),(false,c),(true,d),
      (false,x-a-c),(true,f),(false,b+d+f-x+z)] + 6 =
      96*forwardSevenSecondCore id a b c d x f z + 24*z*(1-z) +
        (a*b+(a+c)*d+x*f)*forwardSevenSecondArea a b c d x f z := by
  simp only [SecondTraceJet.traceSecond,SecondTraceJet.transfer,List.foldr_cons,List.foldr_nil,
    Bool.false_eq_true,ite_false,ite_true,mulMatrix_get,SecondTraceJet.firstRun,SecondTraceJet.secondRun,
    SecondTraceJet.reference,vector_first,vector_middle,vector_last,SecondTraceJet.entry,SecondTraceJet.add,
    SecondTraceJet.mul,id_eq,Int.zero_mul,Int.mul_zero,Int.one_mul,Int.mul_one,Int.zero_add,Int.add_zero,
    forwardSevenSecondCore,forwardSevenSecondArea]
  grind only

/-- The scaled derivative at minus one gives this quartic constraint
for any first-to-first seven-run unit-Jones seed. -/
theorem squared_first_seven_run_second_core_zero
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let x := a.signedCopies+c.signedCopies+e.signedCopies
    let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
    forwardSevenSecondCore id a.signedCopies b.signedCopies c.signedCopies d.signedCopies x f.signedCopies z = 0 := by
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  obtain ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have second := signedSquaredRunSecondScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
  rw [signedSquaredRunSecondScaled_eq_transfer] at second
  simp only [List.map_cons,List.map_nil,ha,hb,hc,hd,he,hf,hg] at second
  have eEq : x-a.signedCopies-c.signedCopies = e.signedCopies := by dsimp [x]; omega
  have gEq : b.signedCopies+d.signedCopies+f.signedCopies-x+z = g.signedCopies := by dsimp [z]; omega
  have zProduct : 24*z*(1-z) = 0 := by
    change z=0 ∨ z=1 at difference
    rcases difference with hz | hz <;> simp [hz]
  have formula := forwardSevenSecond_identity a.signedCopies b.signedCopies c.signedCopies d.signedCopies x f.signedCopies z
  change a.signedCopies*b.signedCopies+(a.signedCopies+c.signedCopies)*d.signedCopies+x*f.signedCopies=0 at area
  rw [eEq,gEq,second,area,zProduct] at formula
  have product : 96*forwardSevenSecondCore id a.signedCopies b.signedCopies c.signedCopies d.signedCopies x f.signedCopies z = 0 := by
    simpa using formula.symm
  exact (Int.mul_eq_zero.mp product).resolve_left (by decide)

end Jones.TL₄.FoldKernelTransfer
