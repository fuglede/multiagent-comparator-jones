import Proofs.FourStrandSquaredSevenFiveLongFifthBalanced
import Proofs.FourStrandSquaredSevenFiveLongFifthOpposite
import Proofs.FourStrandSquaredSevenFiveLongFifthProfiles
import Proofs.FourStrandSquaredSevenFiveLongFifthMinusOne
import Proofs.FourStrandSquaredSevenFiveLongFifthSumOneTrace

/-! Opposite single squares in positions one and five leave only normalized sum one. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private theorem opposite_second_fourth_product (s b d : Int) (short : s=1 ∨ s= -1)
    (profile : (-s).sign=s.sign*b.sign*d.sign) : b*d < 0 := by
  apply Int.neg_of_sign_eq_neg_one
  rw [Int.sign_mul]
  rcases short with rfl | rfl
  · simpa [Int.mul_assoc] using profile.symm
  · change (1:Int) = (-1)*b.sign*d.sign at profile
    grind only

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
    apply opposite_second_fourth_product s _ _ short
    change e.signedCopies= -s at opposite
    simpa only [opposite,show a.signedCopies=s from rfl] using eProfile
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

/-- The first and fifth single squares cannot have opposite signs in a
unit-Jones candidate with five longer runs. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth_opposite
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies)
    (opposite : e.signedCopies = -a.signedCopies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := a.signedCopies
  let C := s*c.signedCopies
  let D := s*d.signedCopies
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  let shift := firstFifthSumOneShift s Z
  let B := s*b.signedCopies
  let F := s*f.signedCopies
  let G := s*g.signedCopies
  have short : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
  have square : s*s=1 := by rcases short with hs | hs <;> rw [hs] <;> decide
  have reflect (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have product (n m : Int) : (s*n)*(s*m)=n*m := by
    calc
      _ = (s*s)*(n*m) := by ac_rfl
      _ = n*m := by rw [square,Int.one_mul]
  have sumOne := squared_first_seven_unitJones_fiveLong_first_fifth_opposite_sum_one
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds opposite unit
  change s*(d.signedCopies+f.signedCopies)=1 at sumOne
  have total : d.signedCopies+f.signedCopies=s := by
    have twice := congrArg (s*·) sumOne
    rwa [reflect,Int.mul_one] at twice
  have fValue : F=1-D := by rw [Int.mul_add] at sumOne; change D+F=1 at sumOne; omega
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  change z=0 ∨ z=1 at diff
  have normalizedDiff : Z=0 ∨ Z=1 := by rcases short with hs | hs <;> simp [Z,hs] <;> omega
  have shiftValue : shift=s*z := by rcases short with hs | hs <;> simp [shift,firstFifthSumOneShift,Z,hs] <;> omega
  have xValue : x=c.signedCopies := by dsimp [x,s]; rw [opposite]; omega
  have bRaw : b.signedCopies= -d.signedCopies-c.signedCopies := by
    change s*b.signedCopies+(s+c.signedCopies)*d.signedCopies+x*f.signedCopies=0 at area
    rw [xValue] at area
    have eq : s*(b.signedCopies+d.signedCopies+c.signedCopies)=0 := by
      rw [← total]
      grind only
    have inner := (Int.mul_eq_zero.mp eq).resolve_left (by omega : s ≠ 0)
    omega
  have bValue : B= -D-C := by dsimp only [B,D,C]; rw [bRaw,Int.mul_sub,Int.mul_neg]
  have gValue : G=1-D-2*C+shift := by
    have gRaw : g.signedCopies=z+s-d.signedCopies-2*c.signedCopies := by
      dsimp only [z]
      rw [xValue,show b.signedCopies+d.signedCopies+f.signedCopies=b.signedCopies+s by omega,bRaw]
      omega
    dsimp only [G]
    rw [gRaw,shiftValue]
    simp only [Int.mul_sub,Int.mul_add,square,D,C]
    grind only
  have ⟨_,eProfile,bgProfile⟩ := squared_first_seven_unitJones_fiveLong_fifth_profile
    v a b c d e f g ha hb hc hd he hf hg positive factor true bounds unit
  have bSign : B*D < 0 := by
    change (s*b.signedCopies)*(s*d.signedCopies) < 0
    rw [product]
    apply opposite_second_fourth_product s _ _ short
    simpa only [opposite,show a.signedCopies=s from rfl] using eProfile
  have gSign : 0 < B*G := by change 0 < (s*b.signedCopies)*(s*g.signedCopies); rwa [product]
  have cLong := c.scaled_signedCopies_long s short (bounds 2)
  have dLong := d.scaled_signedCopies_long s short (bounds 3)
  have fLong : F ≤ -3 ∨ 3 ≤ F := f.scaled_signedCopies_long s short (bounds 5)
  have gLong : G ≤ -3 ∨ 3 ≤ G := g.scaled_signedCopies_long s short (bounds 6)
  rw [fValue] at fLong
  rw [gValue] at gLong gSign
  rw [bValue] at bSign gSign
  let double (r : KernelRun) : KernelRun := {r with copies := 2*r.copies}
  have alt : Alternating (double a) [double b,double c,double d,double e,double f,double g] :=
    .next (by simp [double,ha,hb]) (.next (by simp [double,hb,hc])
      (.next (by simp [double,hc,hd]) (.next (by simp [double,hd,he])
        (.next (by simp [double,he,hf]) (.next (by simp [double,hf,hg]) .last)))))
  have doubledExponent (r : KernelRun) : r.sign.exponent*((double r).copies:Int)=2*r.signedCopies := by
    simp only [double,Int.natCast_mul,KernelRun.signedCopies]
    grind only
  have bRecover : b.signedCopies=s*(-D-C) := by rw [← bValue]; exact (reflect _).symm
  have fRecover : f.signedCopies=s*(1-D) := by rw [← fValue]; exact (reflect _).symm
  have gRecover : g.signedCopies=s*(1-D-2*C+shift) := by rw [← gValue]; exact (reflect _).symm
  have exponents : [double a,double b,double c,double d,double e,double f,double g].map
      (fun r => r.sign.exponent*(r.copies:Int)) =
      [2*s,2*s*(-D-C),2*s*C,2*s*D,-2*s,2*s*(1-D),2*s*(1-D-2*C+shift)] := by
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
    rw [doubledExponent a,doubledExponent b,doubledExponent c,doubledExponent d,doubledExponent e,
      doubledExponent f,doubledExponent g]
    change 2*s=2*s ∧ _
    rw [show 2*s*(-D-C)=2*b.signedCopies by rw [Int.mul_assoc,← bRecover],
      show 2*s*C=2*c.signedCopies by rw [Int.mul_assoc,reflect],
      show 2*s*D=2*d.signedCopies by rw [Int.mul_assoc,reflect],
      show (-2)*s=2*e.signedCopies by rw [opposite]; grind only,
      show 2*s*(1-D)=2*f.signedCopies by rw [Int.mul_assoc,← fRecover],
      show 2*s*(1-D-2*C+shift)=2*g.signedCopies by rw [Int.mul_assoc,← gRecover]]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have target := wordMatrix_trace_target _ (squaredKernel_standardTrace_of_unitJones v
    (kernelRunLetters [a,b,c,d,e,f,g]) factor unit)
  change LaurentCornerMatrix.trace (wordMatrix (squaredRunsSeed [a,b,c,d,e,f,g])) = _ at target
  rw [squaredRunsSeed_eq_kernelRunsSeed] at target
  exact firstFifthOppositeSumOne_trace_ne s Z C D short normalizedDiff cLong dLong fLong bSign
    gLong gSign (double a) (double b) (double c) (double d) (double e) (double f) (double g) ha alt exponents target

end Jones.TL₄.FoldKernelTransfer
