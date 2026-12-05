import Proofs.JonesCrossingSkein
import Proofs.CoxeterClosureComponents
import Proofs.ExactJonesEvaluator
import Proofs.LaurentFirstMoment

/-! First-order consequences of the coefficient skein relation. -/

namespace Jones

open ExactEvaluator SparseLaurent StabilizationSmoothing

def jonesAtOne (b : Braid) : Int := atOne (referencePolynomial b)

def jonesFirstMoment (b : Braid) : Int := firstMoment (referencePolynomial b)

private theorem reference_congr {b c : Braid} (h : jonesCoefficient b = jonesCoefficient c) :
    coefficient (referencePolynomial b) = coefficient (referencePolynomial c) := by
  funext e
  simpa only [referencePolynomial_correct] using congrFun h e

theorem jonesAtOne_congr {b c : Braid} (h : jonesCoefficient b = jonesCoefficient c) :
    jonesAtOne b = jonesAtOne c := atOne_congr (reference_congr h)

theorem jonesFirstMoment_congr {b c : Braid} (h : jonesCoefficient b = jonesCoefficient c) :
    jonesFirstMoment b = jonesFirstMoment c := firstMoment_congr (reference_congr h)

private theorem reference_unknot : coefficient (referencePolynomial unknot) = coefficient [(0,1)] := by
  funext e
  rw [referencePolynomial_correct,jonesCoefficient_eq_one_of_isUnknot (.refl unknot)]
  simp [coefficient,oneCoefficient]

theorem jonesAtOne_unknot : jonesAtOne unknot = 1 :=
  (atOne_congr reference_unknot).trans (atOne_single _ _)

theorem jonesFirstMoment_unknot : jonesFirstMoment unknot = 0 := by
  exact (firstMoment_congr reference_unknot).trans (by simp)

theorem jonesMoments_skein (front back : BraidWord n) (i : Fin n) :
    let p : Braid := ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
    let m : Braid := ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
    let z : Braid := ⟨n,front ++ back⟩
    jonesAtOne p = jonesAtOne m ∧
      jonesFirstMoment p - jonesFirstMoment m =
        -4 * jonesAtOne z - 8 * jonesAtOne p := by
  dsimp only
  let p := referencePolynomial ⟨n,front ++ ⟨i,.positive⟩ :: back⟩
  let m := referencePolynomial ⟨n,front ++ ⟨i,.negative⟩ :: back⟩
  let z := referencePolynomial ⟨n,front ++ back⟩
  let left := addShift (addShift [] p 4 1) m (-4) (-1)
  let right := addShift (addShift [] z (-2) 1) z 2 (-1)
  have same : coefficient left = coefficient right := by
    funext e
    simp only [left,right,coefficient_addShift,p,m,z,referencePolynomial_correct,
      show ∀ k, coefficient [] k = 0 from fun _ => rfl,
      Int.zero_add,Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg,Int.neg_neg]
    simpa only [Int.sub_eq_add_neg] using jonesCoefficient_skein front back i e
  have value := atOne_congr same
  have moment := firstMoment_congr same
  simp only [left,right,atOne_addShift,atOne_nil,Int.zero_add,Int.one_mul,Int.neg_mul] at value
  simp only [left,right,firstMoment_addShift,firstMoment_nil,Int.zero_add,Int.one_mul,Int.neg_mul] at moment
  change atOne p = atOne m ∧
    firstMoment p - firstMoment m = -4 * atOne z - 8 * atOne p
  simp only [atOne] at value ⊢
  exact ⟨by omega,by omega⟩

private theorem bracketCoefficient_widen (word : BraidWord n) (e : Int) :
    bracketCoefficient (word.map Crossing.widen) e =
      -bracketCoefficient word (e-2) - bracketCoefficient word (e+2) := by
  simp only [bracketCoefficient,bracketStates_widen,List.map_map,Function.comp_def]
  generalize bracketStates word = states
  induction states with
  | nil => rfl
  | cons state states ih =>
    obtain ⟨rows,a⟩ := state
    simp only [List.map_cons,List.sum_cons,componentCount_widen] at ih ⊢
    have pos := componentCount_positive rows
    rw [show componentCount rows+1-1 = (componentCount rows-1)+1 by omega,loopPowerCoefficient,ih,
      show e-a-2 = e-2-a by omega,show e-a+2 = e+2-a by omega]
    omega

theorem jonesCoefficient_widen (word : BraidWord n) (e : Int) :
    jonesCoefficient ⟨n+1,word.map Crossing.widen⟩ e =
      -jonesCoefficient ⟨n,word⟩ (e-2) - jonesCoefficient ⟨n,word⟩ (e+2) := by
  let d := (word.map fun x => x.sign.exponent).sum
  have writhe : ((word.map Crossing.widen).map fun x => x.sign.exponent).sum = d := by
    simp [d,List.map_map,Function.comp_def,Crossing.widen]
  change ((if ((word.map Crossing.widen).map fun x => x.sign.exponent).sum % 2 = 0 then 1 else -1) *
      bracketCoefficient (word.map Crossing.widen) (e + 3 * ((word.map Crossing.widen).map
        fun x => x.sign.exponent).sum)) =
    -((if d % 2 = 0 then 1 else -1) * bracketCoefficient word (e-2+3*d)) -
      ((if d % 2 = 0 then 1 else -1) * bracketCoefficient word (e+2+3*d))
  rw [writhe,bracketCoefficient_widen,show e+3*d-2 = e-2+3*d by omega,
    show e+3*d+2 = e+2+3*d by omega]
  simp only [Int.mul_sub,Int.mul_neg]

theorem jonesAtOne_widen (word : BraidWord n) :
    jonesAtOne ⟨n+1,word.map Crossing.widen⟩ = -2 * jonesAtOne ⟨n,word⟩ := by
  have eq : coefficient (referencePolynomial ⟨n+1,word.map Crossing.widen⟩) =
      coefficient (timesLoop (referencePolynomial ⟨n,word⟩)) := by
    funext e
    simp only [referencePolynomial_correct,coefficient_timesLoop,jonesCoefficient_widen]
  exact (atOne_congr eq).trans (atOne_timesLoop _)

end Jones
