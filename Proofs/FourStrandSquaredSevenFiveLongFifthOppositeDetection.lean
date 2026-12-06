import Proofs.FourStrandSquaredSevenFiveLongFifthBalanced
import Proofs.FourStrandSquaredSevenFiveLongFifthOpposite
import Proofs.FourStrandSquaredSevenFiveLongFifthProfiles
import Proofs.FourStrandSquaredSevenFiveLongFifthMinusOne

/-! Opposite single squares in positions one and five leave only normalized sum one. -/

namespace Jones.TL₄.FoldKernelTransfer

/-- With opposite signs at the first and fifth single squares, the
normalized fourth and sixth exponents must sum to one. -/
theorem squared_first_seven_unitJones_fiveLong_first_fifth_opposite_sum_one
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies)
    (opposite : e.signedCopies = -a.signedCopies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies*(d.signedCopies+f.signedCopies)=1 := by
  let s := a.signedCopies
  let p := s*(a.signedCopies+c.signedCopies)
  let D := s*d.signedCopies
  let T := s*(d.signedCopies+f.signedCopies)
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  let B := s*b.signedCopies
  let G := s*g.signedCopies
  let shift := s*z
  have short := a.signedCopies_of_single_square (bounds 0)
  have sSquare : s*s=1 := by rcases short with hs | hs <;> change s=_ at hs <;> rw [hs] <;> decide
  have reflect (x : Int) : s*(s*x)=x := by rw [← Int.mul_assoc,sSquare,Int.one_mul]
  have product (x y : Int) : (s*x)*(s*y)=x*y := by
    calc
      _ = (s*s)*(x*y) := by ac_rfl
      _ = x*y := by rw [sSquare,Int.one_mul]
  have eValue : s*e.signedCopies = -1 := by change e.signedCopies= -s at opposite; rw [opposite,Int.mul_neg,sSquare]
  have cLong := c.scaled_signedCopies_long s short (bounds 2)
  have dLong := d.scaled_signedCopies_long s short (bounds 3)
  have bLong := b.scaled_signedCopies_long s short (bounds 1)
  have gLong := g.scaled_signedCopies_long s short (bounds 6)
  have pLong : p ≤ -2 ∨ 4 ≤ p := by
    have pValue : p=1+s*c.signedCopies := by change s*(s+c.signedCopies)=_; rw [Int.mul_add,sSquare]
    omega
  have tNonzero : T ≠ 0 := Int.mul_ne_zero (by change s=1 ∨ s= -1 at short; omega)
    (squared_first_seven_unitJones_fiveLong_fifth_unbalanced v a b c d e f g
      ha hb hc hd he hf hg positive factor true bounds unit)
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨zCases,init,secondZero,word⟩ := fiveLongFifth_normalized true s a.signedCopies b.signedCopies
    c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z short rfl diff area rfl core
  change (Z=0 ∨ Z=1) at zCases
  change fiveLongFifthInitial id true p D T (s*e.signedCopies) = (s*a.signedCopies,B) at init
  change fiveLongFifthCore id true p D T (s*e.signedCopies) Z=0 at secondZero
  change fiveLongFifthRuns id true s Z p D T (s*e.signedCopies) = _ at word
  rw [eValue] at init secondZero word
  have bValue : B= -D-(p-1)*T := by
    have snd := congrArg Prod.snd init
    change -1*D-(p+(-1))*T = B at snd
    simpa [Int.sub_eq_add_neg] using snd.symm
  have gValue : G=B+T-(p-1)+shift := by
    have term := congrArg (fun ws : List (Bool × Int) => ws[6]!.2) word
    change (if s=1 then Z else 1-Z)+s*((fiveLongFifthInitial id true p D T (-1)).2+T-(p+(-1)))=g.signedCopies at term
    rw [init] at term
    have zRecover : (if s=1 then Z else 1-Z)=z := by
      change s=1 ∨ s= -1 at short
      rcases short with hs | hs <;> simp [Z,hs] <;> omega
    rw [zRecover] at term
    have term := congrArg (s*·) term
    rw [Int.mul_add,reflect] at term
    change shift+(B+T-(p+(-1)))=G at term
    omega
  have ⟨_,eProfile,bgProfile⟩ := squared_first_seven_unitJones_fiveLong_fifth_profile
    v a b c d e f g ha hb hc hd he hf hg positive factor true bounds unit
  have bSign : B*D < 0 := by
    change (s*b.signedCopies)*(s*d.signedCopies)<0
    rw [product]
    apply Int.neg_of_sign_eq_neg_one
    rw [Int.sign_mul]
    change e.signedCopies= -s at opposite
    have eq : (-s).sign = s.sign*(b.signedCopies.sign*d.signedCopies.sign) := by
      simpa only [opposite,show a.signedCopies=s from rfl,Int.mul_assoc] using eProfile
    change s=1 ∨ s= -1 at short
    rcases short with hs | hs
    · simpa [hs] using eq.symm
    · simp [hs] at eq
      omega
  have bgSign : 0 < B*G := by
    change 0 < (s*b.signedCopies)*(s*g.signedCopies)
    rwa [product]
  have shiftLower : -1 ≤ shift := by
    change s=1 ∨ s= -1 at short
    change z=0 ∨ z=1 at diff
    rcases short with hs | hs <;> rcases diff with hz | hz <;> simp [shift,hs,hz]
  change B ≤ -3 ∨ 3 ≤ B at bLong
  change G ≤ -3 ∨ 3 ≤ G at gLong
  rw [gValue] at gLong bgSign
  rw [bValue] at bLong bSign gLong bgSign
  have rows := fiveLongFifthOpposite_sum_small p D T Z shift pLong dLong bLong bSign
    gLong bgSign shiftLower zCases tNonzero secondZero
  rcases rows with one | ⟨minus,negative⟩
  · exact one
  · exfalso
    rw [minus,fiveLongFifthCore_first_negative] at secondZero
    have pNe : p-1 ≠ 0 := by omega
    have root := (Int.mul_eq_zero.mp secondZero).resolve_left (Int.mul_ne_zero pNe (by decide))
    have thirdZero := signedSquaredRunThirdScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
    rw [minus] at word
    have listed : [a,b,c,d,e,f,g].map (fun r => (r.second,r.signedCopies)) =
        fiveLongFifthRuns id true s Z p D (-1) (-1) := by
      rw [word]
      simp [ha,hb,hc,hd,he,hf,hg]
    rw [listed,signedSquaredRunThirdScaled_eq_transfer] at thirdZero
    exact (Int.ne_of_gt (fiveLongFifthMinusOne_traceThird_pos s Z p D short zCases negative root)) thirdZero

end Jones.TL₄.FoldKernelTransfer
