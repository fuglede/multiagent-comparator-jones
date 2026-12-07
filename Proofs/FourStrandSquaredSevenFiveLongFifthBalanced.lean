import Proofs.FourStrandSquaredSevenFiveLongFifthNormalize
import Proofs.FourStrandSquaredSevenFiveLongFifthBalancedTrace
import Proofs.FourStrandSquaredSevenFiveLongSeparatedDetection
import Proofs.FourStrandThirdTraceAgreement

/-! The two longer second-generator exponents cannot sum to zero. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private theorem positive_balanced_root (p d z : Int) (dn : d ≠ 0)
    (root : fiveLongFifthCore id true p d 0 1 z=0) : p = -d := by
  rw [fiveLongFifthCore_first_positive_balanced] at root
  have odd : 2*p+3-2*z ≠ 0 := by omega
  have zero := (Int.mul_eq_zero.mp root).resolve_right odd
  have sumZero := (Int.mul_eq_zero.mp zero).resolve_left (Int.mul_ne_zero (by decide) dn)
  omega

private theorem negative_balanced_root (p d z : Int) (dn : d ≠ 0)
    (root : fiveLongFifthCore id true p d 0 (-1) z=0) : p=1 := by
  rw [fiveLongFifthCore_first_negative_balanced] at root
  have odd : 2*p+1-2*z+2*d ≠ 0 := by omega
  have zero := (Int.mul_eq_zero.mp root).resolve_right odd
  have differenceZero := (Int.mul_eq_zero.mp zero).resolve_left (Int.mul_ne_zero (by decide) dn)
  omega

private theorem balanced_core_and_trace (first : Bool) (s z p d e : Int)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1)
    (dLong : d ≤ -3 ∨ 3 ≤ d)
    (thirdNonzero : p-(fiveLongFifthInitial id first p d 0 e).1 ≠ 0)
    (terminalLong : let g := (if s=1 then z else 1-z)+s*((fiveLongFifthInitial id first p d 0 e).2+0-(p+e))
      g ≤ -3 ∨ 3 ≤ g)
    (secondZero : fiveLongFifthCore id first p d 0 e z=0)
    (thirdZero : ThirdTraceJet.traceThird id (fiveLongFifthRuns id first s z p d 0 e)=0) : False := by
  have dn : d ≠ 0 := by omega
  cases first
  · have swapped : fiveLongFifthCore id true (-p) (-d) 0 (-e) (1-z)=0 := by
      have shortNeg : -e=1 ∨ -e= -1 := by omega
      have eq := fiveLongFifthCore_swap (-p) (-d) 0 (-e) (1-z) shortNeg
      simpa only [Int.neg_neg,Int.neg_zero,show 1-(1-z)=z by omega,secondZero] using eq
    rcases short with rfl | rfl
    · have eq := negative_balanced_root (-p) (-d) (1-z) (by omega) swapped
      have pValue : p= -1 := by omega
      subst p
      rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> simp [fiveLongFifthInitial] at terminalLong
    · have eq := positive_balanced_root (-p) (-d) (1-z) (by omega) (by simpa using swapped)
      have pValue : p= -d := by omega
      apply thirdNonzero
      simp [pValue,fiveLongFifthInitial]
  · rcases short with rfl | rfl
    · have pValue := positive_balanced_root p d z dn secondZero
      subst p
      have runs : fiveLongFifthRuns id true s z (-d) d 0 1 = fiveLongFifthBalancedRuns id s z d := by
        simp [fiveLongFifthRuns,fiveLongFifthInitial,fiveLongFifthBalancedRuns]
        refine ⟨?_,?_,?_⟩ <;> grind only
      rw [runs] at thirdZero
      exact fiveLongFifthBalanced_traceThird_ne s z d sign diff dLong thirdZero
    · have pValue := negative_balanced_root p d z dn secondZero
      exact thirdNonzero (by simp [pValue,fiveLongFifthInitial])

/-- On either of the remaining position representatives, a unit-Jones
candidate has nonzero sum of the fourth and sixth signed exponents. -/
theorem squared_first_seven_unitJones_fiveLong_fifth_unbalanced
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (first : Bool)
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = (if first then 0 else 1) ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    d.signedCopies+f.signedCopies ≠ 0 := by
  intro balanced
  let s := if first then a.signedCopies else b.signedCopies
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let P := s*(a.signedCopies+c.signedCopies)
  let D := s*d.signedCopies
  let T := s*(d.signedCopies+f.signedCopies)
  let E := s*e.signedCopies
  let Z := if s=1 then z else 1-z
  have sign : s=1 ∨ s= -1 := by
    cases first
    · exact b.signedCopies_of_single_square (bounds 1)
    · exact a.signedCopies_of_single_square (bounds 0)
  have tZero : T=0 := by simp [T,balanced]
  have eBound : e.copies = 1 := by cases first <;> exact bounds 4
  have eShort := e.signedCopies_of_single_square eBound
  have eSign : E=1 ∨ E= -1 := by
    rcases sign with hs | hs <;> rcases eShort with he | he <;> simp [E,hs,he]
  have dBound : 3 ≤ d.copies := by cases first <;> exact bounds 3
  have gBound : 3 ≤ g.copies := by cases first <;> exact bounds 6
  have dLong := d.scaled_signedCopies_long s sign dBound
  have gLong := g.scaled_signedCopies_long 1 (by simp) gBound
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨zCases,init,secondZero,word⟩ := fiveLongFifth_normalized first s a.signedCopies b.signedCopies
    c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z sign rfl diff area rfl core
  change (Z=0 ∨ Z=1) at zCases
  change fiveLongFifthInitial id first P D T E = (s*a.signedCopies,s*b.signedCopies) at init
  change fiveLongFifthCore id first P D T E Z=0 at secondZero
  change fiveLongFifthRuns id first s Z P D T E = _ at word
  rw [tZero] at init secondZero word
  have thirdNonzero : P-(fiveLongFifthInitial id first P D 0 E).1 ≠ 0 := by
    rw [init]
    change s*(a.signedCopies+c.signedCopies)-s*a.signedCopies ≠ 0
    rw [Int.mul_add,show s*a.signedCopies+s*c.signedCopies-s*a.signedCopies=s*c.signedCopies by omega]
    exact Int.mul_ne_zero (by omega) (c.signedCopies_ne_zero (positive _ (by simp)))
  have gValue := congrArg (fun ws : List (Bool × Int) => ws[6]!.2) word
  change (if s=1 then Z else 1-Z)+s*((fiveLongFifthInitial id first P D 0 E).2+0-(P+E))=g.signedCopies at gValue
  have thirdZero := signedSquaredRunThirdScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have listed : [a,b,c,d,e,f,g].map (fun r => (r.second,r.signedCopies)) =
      fiveLongFifthRuns id first s Z P D 0 E := by
    rw [word]
    simp [ha,hb,hc,hd,he,hf,hg]
  rw [listed,signedSquaredRunThirdScaled_eq_transfer] at thirdZero
  exact balanced_core_and_trace first s Z P D E sign zCases eSign dLong thirdNonzero
    (by simpa only [gValue,Int.one_mul] using gLong) secondZero thirdZero

end Jones.TL₄.FoldKernelTransfer
