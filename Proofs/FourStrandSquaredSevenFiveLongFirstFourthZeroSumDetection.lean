import Proofs.FourStrandSquaredSevenFiveLongFirstFourthSameDetection
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthZeroSumTrace
import Proofs.FourStrandThirdTraceAgreement

/-! The third-derivative obstruction removes the zero-sum row. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

/-- The first-fourth single-square positions force normalized prefix sum two. -/
theorem squared_first_seven_unitJones_fiveLong_first_fourth_sum_two
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies*(a.signedCopies+c.signedCopies+e.signedCopies)=2 := by
  have rows := squared_first_seven_unitJones_fiveLong_first_fourth_sum_zero_or_two
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  rcases rows with zero | two
  · exfalso
    let s := a.signedCopies
    let x := s+c.signedCopies+e.signedCopies
    let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
    let Z := if s=1 then z else 1-z
    let B := s*b.signedCopies
    let C := s*c.signedCopies
    let F := s*f.signedCopies
    have short : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
    have same := squared_first_seven_unitJones_fiveLong_first_fourth_sameSign
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
    change d.signedCopies=s at same
    have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
    change B+(s+c.signedCopies)*d.signedCopies+x*f.signedCopies=0 at area
    change z=0 ∨ z=1 at diff
    have xZero : x=0 := (Int.mul_eq_zero.mp zero).resolve_left (by omega : s ≠ 0)
    have square : s*s=1 := by rcases short with hs | hs <;> rw [hs] <;> decide
    have reflect (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
    have cross : (s+c.signedCopies)*s=1+C := by rw [Int.add_mul,square,Int.mul_comm c.signedCopies s]
    rw [same,cross,xZero,Int.zero_mul,Int.add_zero] at area
    have cValue : -1-B=C := by omega
    have zNorm : Z=0 ∨ Z=1 := by rcases short with hs | hs <;> simp [Z,hs] <;> omega
    have zRestore : (if s=1 then Z else 1-Z)=z := by rcases short with hs | hs <;> simp [Z,hs] <;> omega
    have bValue : s*B=b.signedCopies := reflect _
    have bThird : s*(-1-B)=c.signedCopies := by rw [cValue]; exact reflect _
    have fValue : s*F=f.signedCopies := reflect _
    have eValue : s*B=e.signedCopies := by
      rw [Int.mul_sub,Int.mul_neg_one,bValue] at bThird
      dsimp only [x] at xZero
      omega
    have gValue : (if s=1 then Z else 1-Z)+s*(B+1+F)=g.signedCopies := by
      rw [zRestore,Int.mul_add,Int.mul_add,Int.mul_one,bValue,fValue]
      dsimp only [z]
      rw [xZero,same]
      omega
    have word : ([a,b,c,d,e,f,g].map fun r => (r.second,r.signedCopies)) =
        fiveLongFirstFourthZeroSumRuns id s Z B F := by
      simp [fiveLongFirstFourthZeroSumRuns,ha,hb,hc,hd,he,hf,hg,bValue,bThird,fValue,gValue,s]
      exact ⟨same,eValue.symm.trans bValue⟩
    have bLong := b.scaled_signedCopies_long s short (bounds 1)
    have cLong := c.scaled_signedCopies_long s short (bounds 2)
    have fLong := f.scaled_signedCopies_long s short (bounds 5)
    change B ≤ -3 ∨ 3 ≤ B at bLong
    change C ≤ -3 ∨ 3 ≤ C at cLong
    change F ≤ -3 ∨ 3 ≤ F at fLong
    have thirdZero := signedSquaredRunThirdScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
    rw [word,signedSquaredRunThirdScaled_eq_transfer,
      fiveLongFirstFourthZeroSum_traceThird s Z B F short zNorm] at thirdZero
    have qNe := fiveLongFirstFourthZeroSumQuadratic_ne B F Z zNorm (by omega) (by omega) (by omega)
    have scaleNe : 6912*B*(B+1) ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero (by decide) (by omega)) (by omega)
    exact Int.mul_ne_zero scaleNe qNe thirdZero
  · exact two

end Jones.TL₄.FoldKernelTransfer
