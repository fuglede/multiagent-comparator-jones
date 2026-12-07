import Proofs.FourStrandSquaredSevenFiveLongFifthOpposite
import Proofs.FourStrandSquaredSevenFiveLongFifthEqual
import Proofs.FourStrandSquaredSevenFiveLongFifthDetection

/-! Bounds on the normalized sum for the remaining second-fifth positions. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

/-- Outside five central prefix sums, the second derivative restricts the
fourth-plus-sixth sum in the remaining second-fifth case. -/
theorem fiveLongSecondFifth_sum_cases (p d t e z : Int) (outside : p ≤ -4 ∨ 2 ≤ p)
    (short : e=1 ∨ e= -1) (diff : z=0 ∨ z=1) (unbalanced : t ≠ 0)
    (dLong : d ≤ -3 ∨ 3 ≤ d) (fLong : t-d ≤ -3 ∨ 3 ≤ t-d)
    (aLong : e*d-(p+e)*t ≤ -3 ∨ 3 ≤ e*d-(p+e)*t)
    (df : d*(t-d) < 0)
    (ad : if e=1 then 0 < (e*d-(p+e)*t)*d else (e*d-(p+e)*t)*d < 0)
    (core : fiveLongFifthCore id false p d t e z=0) :
    if e=1 then t= -1 ∨ t=1 ∨ t= -3 else t=1 ∨ (t=2 ∧ z=1 ∧ p ≤ -4) := by
  have oppositeSign : -e=1 ∨ -e= -1 := by omega
  have coreSwap := fiveLongFifthCore_swap (-p) (-d) (-t) (-e) (1-z) oppositeSign
  have normalized : fiveLongFifthCore id true (-p) (-d) (-t) (-e) (1-z)=0 := by
    rw [coreSwap,Int.neg_neg,Int.neg_neg,Int.neg_neg,Int.neg_neg,show 1-(1-z)=z by omega]
    exact core
  have diff' : 1-z=0 ∨ 1-z=1 := by omega
  have tNe : -t ≠ 0 := by omega
  have dLong' : -d ≤ -3 ∨ 3 ≤ -d := by omega
  rcases short with rfl | rfl
  · have eq : -(-d)-(-p-1)*(-t) = 1*d-(p+1)*t := by grind only
    have bLong' : -(-d)-(-p-1)*(-t) ≤ -3 ∨ 3 ≤ -(-d)-(-p-1)*(-t) := by rwa [eq]
    have bSign : (-(-d)-(-p-1)*(-t))*(-d) < 0 := by
      rw [eq,Int.mul_neg]
      change 0 < (1*d-(p+1)*t)*d at ad
      omega
    have rows := fiveLongFifthOpposite_sum_cases (-p) (-d) (-t) (1-z) (by omega) dLong'
      bLong' bSign diff' tNe normalized
    change t= -1 ∨ t=1 ∨ t= -3
    omega
  · let x := -p+1
    have xLong : x ≤ -1 ∨ 5 ≤ x := by dsimp [x]; omega
    have fLong' : -t-(-d) ≤ -3 ∨ 3 ≤ -t-(-d) := by omega
    have eq : -d-x*(-t) = (-1)*d-(p+(-1))*t := by dsimp [x]; grind only
    have bLong' : -d-x*(-t) ≤ -3 ∨ 3 ≤ -d-x*(-t) := by rwa [eq]
    have bSign : 0 < (-d-x*(-t))*(-d) := by
      rw [eq,Int.mul_neg]
      change ((-1)*d-(p+(-1))*t)*d < 0 at ad
      omega
    have df' : (-d)*(-t-(-d)) < 0 := by
      have flip : (-d)*(-t-(-d))=d*(t-d) := by grind only
      rwa [flip]
    have core' : fiveLongFifthCore id true (x-1) (-d) (-t) 1 (1-z)=0 := by
      rw [show x-1= -p by dsimp [x]; omega]
      exact normalized
    have rows := fiveLongFifthEqual_sum_small x (-d) (-t) (1-z) xLong dLong' fLong' bLong' df' bSign diff' tNe core'
    change t=1 ∨ (t=2 ∧ z=1 ∧ p ≤ -4)
    dsimp only [x] at rows
    omega

/-- The remaining five-longer-run unit-Jones candidates either have a
central prefix sum or one of the indicated fourth-plus-sixth sums. -/
theorem squared_first_seven_unitJones_fiveLong_second_fifth_prefix_or_sum
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    let s := b.signedCopies
    let p := s*(a.signedCopies+c.signedCopies)
    let t := s*(d.signedCopies+f.signedCopies)
    let E := s*e.signedCopies
    let z := a.signedCopies+c.signedCopies+e.signedCopies+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
    let Z := if s=1 then z else 1-z
    (-3 ≤ p ∧ p ≤ 1) ∨ (if E=1 then t= -1 ∨ t=1 ∨ t= -3 else t=1 ∨ (t=2 ∧ Z=1 ∧ p ≤ -4)) := by
  let s := b.signedCopies
  let P := s*(a.signedCopies+c.signedCopies)
  let D := s*d.signedCopies
  let T := s*(d.signedCopies+f.signedCopies)
  let E := s*e.signedCopies
  let z := a.signedCopies+c.signedCopies+e.signedCopies+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  let A := s*a.signedCopies
  have bounds := squared_first_seven_unitJones_fiveLong_remaining_second_fifth
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  have sShort : s=1 ∨ s= -1 := b.signedCopies_of_single_square (bounds 1)
  have eShort := e.signedCopies_of_single_square (bounds 4)
  have eUnit : E=1 ∨ E= -1 := by
    rcases sShort with hs | hs <;> rcases eShort with he | he <;> simp [E,hs,he]
  have sSquare : s*s=1 := by rcases sShort with hs | hs <;> rw [hs] <;> decide
  have unitSign (i : Int) (h : i=1 ∨ i= -1) : i.sign=i := by rcases h with rfl | rfl <;> decide
  change (-3 ≤ P ∧ P ≤ 1) ∨ (if E=1 then T= -1 ∨ T=1 ∨ T= -3 else T=1 ∨ (T=2 ∧ Z=1 ∧ P ≤ -4))
  by_cases outside : P ≤ -4 ∨ 2 ≤ P
  · right
    have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
    have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
    have ⟨zCases,init,secondZero,_⟩ := fiveLongFifth_normalized false s a.signedCopies b.signedCopies
      c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z sShort rfl diff area rfl core
    have aval : E*D-(P+E)*T=A := congrArg Prod.fst init
    have fval : T-D=s*f.signedCopies := by dsimp [T,D]; rw [Int.mul_add]; omega
    have product (n m : Int) : (s*n)*(s*m)=n*m := by
      calc
        _ = (s*s)*(n*m) := by ac_rfl
        _ = n*m := by rw [sSquare,Int.one_mul]
    have ⟨df,eProfile,_⟩ := squared_first_seven_unitJones_fiveLong_fifth_profile
      v a b c d e f g ha hb hc hd he hf hg positive factor false bounds unit
    have ad : (A*D).sign=E := by
      change ((s*a.signedCopies)*(s*d.signedCopies)).sign=s*e.signedCopies
      rw [product,Int.sign_mul]
      rw [unitSign _ eShort,unitSign s sShort] at eProfile
      change e.signedCopies=a.signedCopies.sign*s*d.signedCopies.sign at eProfile
      rw [eProfile]
      calc
        a.signedCopies.sign*d.signedCopies.sign = (s*s)*(a.signedCopies.sign*d.signedCopies.sign) := by rw [sSquare,Int.one_mul]
        _ = _ := by ac_rfl
    have aLong : E*D-(P+E)*T ≤ -3 ∨ 3 ≤ E*D-(P+E)*T := by
      rw [aval]
      exact a.scaled_signedCopies_long s sShort (bounds 0)
    have dLong : D ≤ -3 ∨ 3 ≤ D := d.scaled_signedCopies_long s sShort (bounds 3)
    have fLong : T-D ≤ -3 ∨ 3 ≤ T-D := by rw [fval]; exact f.scaled_signedCopies_long s sShort (bounds 5)
    have df' : D*(T-D)<0 := by rw [fval,product]; exact df
    have ad' : if E=1 then 0 < (E*D-(P+E)*T)*D else (E*D-(P+E)*T)*D < 0 := by
      rw [aval]
      rcases eUnit with hp | hn
      · rw [hp,ite_eq_left rfl]
        exact Int.pos_of_sign_eq_one (ad.trans hp)
      · rw [hn,ite_eq_right (by decide : (-1:Int) ≠ 1)]
        exact Int.neg_of_sign_eq_neg_one (ad.trans hn)
    have tNe : T ≠ 0 := Int.mul_ne_zero (by omega : s ≠ 0)
      (squared_first_seven_unitJones_fiveLong_fifth_unbalanced v a b c d e f g
        ha hb hc hd he hf hg positive factor false bounds unit)
    exact fiveLongSecondFifth_sum_cases P D T E Z outside eUnit zCases tNe dLong fLong aLong df' ad' secondZero
  · left
    omega

end Jones.TL₄.FoldKernelTransfer
