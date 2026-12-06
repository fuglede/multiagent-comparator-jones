import Proofs.FourStrandSquaredSevenFiveLongFifthBalanced
import Proofs.FourStrandSquaredSevenFiveLongFifthEqual
import Proofs.FourStrandSquaredSevenFiveLongFifthEqualTrace
import Proofs.FourStrandSquaredSevenFiveLongFifthProfiles

/-! Equal first-fifth single squares exclude unit Jones. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private theorem equal_second_fourth_product (s b d : Int) (short : s=1 ∨ s= -1)
    (profile : s.sign=s.sign*b.sign*d.sign) : 0 < b*d := by
  apply Int.pos_of_sign_eq_one
  rw [Int.sign_mul]
  rcases short with rfl | rfl
  · simpa [Int.mul_assoc] using profile.symm
  · change (-1:Int) = (-1)*b.sign*d.sign at profile
    grind only

/-- The first and fifth single squares cannot have equal signs in a
unit-Jones candidate with five longer runs. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fifth_equal
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies)
    (same : e.signedCopies = a.signedCopies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := a.signedCopies
  let z := a.signedCopies+c.signedCopies+e.signedCopies+g.signedCopies-
    (b.signedCopies+d.signedCopies+f.signedCopies)
  let P := s*(a.signedCopies+c.signedCopies)
  let X := P+1
  let D := s*d.signedCopies
  let T := s*(d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  let B := s*b.signedCopies
  let F := s*f.signedCopies
  let G := s*g.signedCopies
  let shift := FirstFifthEqual.shift s Z
  have short : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
  have square : s*s=1 := by rcases short with hs | hs <;> rw [hs] <;> decide
  have reflect (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have product (n m : Int) : (s*n)*(s*m)=n*m := by
    calc
      _ = (s*s)*(n*m) := by ac_rfl
      _ = n*m := by rw [square,Int.one_mul]
  have eValue : s*e.signedCopies=1 := by rw [same]; exact square
  have cValue : s*c.signedCopies=X-2 := by
    change s*c.signedCopies = s*(s+c.signedCopies)+1-2
    rw [Int.mul_add,square]
    omega
  have fValue : F=T-D := by change s*f.signedCopies=s*(d.signedCopies+f.signedCopies)-s*d.signedCopies; rw [Int.mul_add]; omega
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  change z=0 ∨ z=1 at diff
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨zCases,init,secondZero,word⟩ := fiveLongFifth_normalized true s a.signedCopies b.signedCopies
    c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z short rfl diff area rfl core
  change (Z=0 ∨ Z=1) at zCases
  change fiveLongFifthInitial id true P D T (s*e.signedCopies) = (s*a.signedCopies,B) at init
  change fiveLongFifthCore id true P D T (s*e.signedCopies) Z=0 at secondZero
  change fiveLongFifthRuns id true s Z P D T (s*e.signedCopies) = _ at word
  rw [eValue] at init secondZero word
  have bValue : B=D-X*T := by
    have second := congrArg Prod.snd init
    change 1*D-X*T=B at second
    simpa only [Int.one_mul] using second.symm
  have gValue : G=B+T-X+shift := by
    have terminal := congrArg (fun ws : List (Bool × Int) => ws[6]!.2) word
    change (if s=1 then Z else 1-Z)+s*((fiveLongFifthInitial id true P D T 1).2+T-X)=g.signedCopies at terminal
    rw [init] at terminal
    have zRecover : (if s=1 then Z else 1-Z)=z := by rcases short with hs | hs <;> simp [Z,hs] <;> omega
    have shiftValue : shift=s*z := by rcases short with hs | hs <;> simp [shift,FirstFifthEqual.shift,Z,hs] <;> omega
    rw [zRecover] at terminal
    have terminal := congrArg (s*·) terminal
    rw [Int.mul_add,reflect,← shiftValue] at terminal
    change shift+(B+T-X)=G at terminal
    omega
  have ⟨dfProfile,eProfile,bgProfile⟩ := squared_first_seven_unitJones_fiveLong_fifth_profile
    v a b c d e f g ha hb hc hd he hf hg positive factor true bounds unit
  have df : D*F < 0 := by change (s*d.signedCopies)*(s*f.signedCopies) < 0; rwa [product]
  have bd : 0 < B*D := by
    change 0 < (s*b.signedCopies)*(s*d.signedCopies)
    rw [product]
    apply equal_second_fourth_product s _ _ short
    simpa only [same,show a.signedCopies=s from rfl] using eProfile
  have bg : 0 < B*G := by change 0 < (s*b.signedCopies)*(s*g.signedCopies); rwa [product]
  have cLong := c.scaled_signedCopies_long s short (bounds 2)
  have xLong : X ≤ -1 ∨ 5 ≤ X := by rw [cValue] at cLong; omega
  have dLong : D ≤ -3 ∨ 3 ≤ D := d.scaled_signedCopies_long s short (bounds 3)
  have fLong : F ≤ -3 ∨ 3 ≤ F := f.scaled_signedCopies_long s short (bounds 5)
  have bLong : B ≤ -3 ∨ 3 ≤ B := b.scaled_signedCopies_long s short (bounds 1)
  have gLong : G ≤ -3 ∨ 3 ≤ G := g.scaled_signedCopies_long s short (bounds 6)
  rw [fValue] at fLong df
  rw [gValue] at gLong bg
  rw [bValue] at bLong bd gLong bg
  have tNonzero : T ≠ 0 := Int.mul_ne_zero (by omega : s ≠ 0)
    (squared_first_seven_unitJones_fiveLong_fifth_unbalanced v a b c d e f g
      ha hb hc hd he hf hg positive factor true bounds unit)
  have pValue : P=X-1 := by dsimp [X]; omega
  rw [pValue] at secondZero
  have rows := fiveLongFifthEqual_sum_small X D T Z xLong dLong fLong bLong df bd zCases tNonzero secondZero
  let double (r : KernelRun) : KernelRun := {r with copies := 2*r.copies}
  have alt : Alternating (double a) [double b,double c,double d,double e,double f,double g] :=
    .next (by simp [double,ha,hb]) (.next (by simp [double,hb,hc])
      (.next (by simp [double,hc,hd]) (.next (by simp [double,hd,he])
        (.next (by simp [double,he,hf]) (.next (by simp [double,hf,hg]) .last)))))
  have doubledExponent (r : KernelRun) : r.sign.exponent*((double r).copies:Int)=2*r.signedCopies := by
    simp only [double,Int.natCast_mul,KernelRun.signedCopies]
    grind only
  have bRecover : b.signedCopies=s*(D-X*T) := by rw [← bValue]; exact (reflect _).symm
  have cRecover : c.signedCopies=s*(X-2) := by rw [← cValue]; exact (reflect _).symm
  have fRecover : f.signedCopies=s*(T-D) := by rw [← fValue]; exact (reflect _).symm
  have gRecover : g.signedCopies=s*(D-X*T+T-X+shift) := by rw [← bValue,← gValue]; exact (reflect _).symm
  have exponents : [double a,double b,double c,double d,double e,double f,double g].map
      (fun r => r.sign.exponent*(r.copies:Int)) =
      [2*s,2*s*(D-X*T),2*s*(X-2),2*s*D,2*s,2*s*(T-D),2*s*(D-X*T+T-X+shift)] := by
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
    rw [doubledExponent a,doubledExponent b,doubledExponent c,doubledExponent d,doubledExponent e,
      doubledExponent f,doubledExponent g]
    rw [show 2*s*(D-X*T)=2*b.signedCopies by rw [Int.mul_assoc,← bRecover],
      show 2*s*(X-2)=2*c.signedCopies by rw [Int.mul_assoc,← cRecover],
      show 2*s*D=2*d.signedCopies by rw [Int.mul_assoc,reflect],same,
      show 2*s*(T-D)=2*f.signedCopies by rw [Int.mul_assoc,← fRecover],
      show 2*s*(D-X*T+T-X+shift)=2*g.signedCopies by rw [Int.mul_assoc,← gRecover]]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have target := wordMatrix_trace_target _ (squaredKernel_standardTrace_of_unitJones v
    (kernelRunLetters [a,b,c,d,e,f,g]) factor unit)
  change LaurentCornerMatrix.trace (wordMatrix (squaredRunsSeed [a,b,c,d,e,f,g])) = _ at target
  rw [squaredRunsSeed_eq_kernelRunsSeed] at target
  exact firstFifthEqual_trace_ne s Z X D T short zCases rows xLong dLong fLong bLong gLong df bd bg
    (double a) (double b) (double c) (double d) (double e) (double f) (double g) ha alt exponents target

end Jones.TL₄.FoldKernelTransfer
