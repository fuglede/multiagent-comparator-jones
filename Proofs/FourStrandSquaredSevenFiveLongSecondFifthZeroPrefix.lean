import Proofs.FourStrandSquaredSevenFiveLongFifthDetection
import Proofs.FourStrandSquaredSevenFiveLongSecondFifthZeroPrefixCertificate

/-! A five-longer-run unit-Jones candidate has nonzero first-generator prefix through run five. -/

namespace Jones.TL₄.FoldKernelTransfer

open SparseLaurent LaurentCornerMatrix Lean.Grind SecondFifthZeroPrefix
open AffineLaurent (Exponent specialize degree_scale degree_add degree_fixed)

private theorem degree_on_region (s z e : Int) (r : Region) (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y)
    (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1) (short : e=1 ∨ e= -1) :
    16 < (leading s z e r).degree x y := by
  rcases sign with rfl | rfl <;> rcases diff with rfl | rfl <;> rcases short with rfl | rfl <;>
    cases r <;> simp [leading,shift,Exponent.degree] <;> omega

private theorem region_cover (s z D T : Int) (dLong : D ≤ -3 ∨ 3 ≤ D)
    (fLong : T-D ≤ -3 ∨ 3 ≤ T-D) (gLong : 1+T+shift s z ≤ -3 ∨ 3 ≤ 1+T+shift s z)
    (df : D*(T-D) < 0) :
    ∃ r : Region, ∃ x y : Int, 0 ≤ x ∧ 0 ≤ y ∧
      (regionExponents s z r).1.degree x y=D ∧ (regionExponents s z r).2.degree x y=T := by
  rcases gLong with lowG | highG
  · rcases dLong with lowD | highD
    · have fPos := Int.pos_of_mul_neg_right df (by omega : D < 0)
      have bound : D ≤ T-3 := by omega
      refine ⟨.negativeTerminalNegativeFourth,-4-shift s z-T,T-3-D,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega
    · refine ⟨.negativeTerminalPositiveFourth,-4-shift s z-T,D-3,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega
  · rcases dLong with lowD | highD
    · refine ⟨.positiveTerminalNegativeFourth,T-2+shift s z,-3-D,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega
    · have fNeg := Int.neg_of_mul_neg_right df (by omega : 0 < D)
      have bound : T+3 ≤ D := by omega
      refine ⟨.positiveTerminalPositiveFourth,T-2+shift s z,D-T-3,by omega,by omega,?_⟩
      simp only [regionExponents,Exponent.degree]
      constructor <;> omega

private theorem trace_ne (s z e D T : Int) (sign : s=1 ∨ s= -1) (diff : z=0 ∨ z=1)
    (short : e=1 ∨ e= -1) (dLong : D ≤ -3 ∨ 3 ≤ D) (fLong : T-D ≤ -3 ∨ 3 ≤ T-D)
    (gLong : 1+T+shift s z ≤ -3 ∨ 3 ≤ 1+T+shift s z) (df : D*(T-D) < 0)
    (r₁ r₂ r₃ r₄ r₅ r₆ r₇ : KernelRun) (first : r₁.second = false)
    (alt : Alternating r₁ [r₂,r₃,r₄,r₅,r₆,r₇])
    (values : [r₁,r₂,r₃,r₄,r₅,r₆,r₇].map (fun r => r.sign.exponent*(r.copies:Int)) =
      [2*s*(e*D),2*s,2*s*(-e-e*D),2*s*D,2*s*e,2*s*(T-D),2*s*(1+T+shift s z)]) :
    trace (wordMatrix (kernelRunsSeed [r₁,r₂,r₃,r₄,r₅,r₆,r₇])) ≠ -(monomial 2) := by
  intro target
  obtain ⟨r,x,y,nx,ny,dValue,tValue⟩ := region_cover s z D T dLong fLong gLong df
  have actual := leading_eq s z e r x y nx ny sign diff short
  have above := degree_on_region s z e r x y nx ny sign diff short
  have exponentValues : ((firstExponent s e)::remainingExponents s z e).map (fun w => w.degree D T) =
      [r₁,r₂,r₃,r₄,r₅,r₆,r₇].map (fun r => r.sign.exponent*(r.copies:Int)) := by
    rw [values]
    simp only [firstExponent,remainingExponents,List.map_cons,List.map_nil,
      degree_scale,degree_add,degree_fixed,List.cons.injEq,and_true]
    simp only [Exponent.degree,Int.one_mul,Int.zero_mul,Int.zero_add,Int.add_zero]
    repeat' constructor <;> grind only
  have exactTrace := affineKernelTrace_eq D T (firstExponent s e) (remainingExponents s z e) r₁ _ alt exponentValues
  rw [first,target] at exactTrace
  change specialize D T (affineKernelTrace false (firstExponent s e) (remainingExponents s z e)) =
    basisFactor^7 * -(monomial 2) at exactTrace
  rw [specialize_regionTrace s z e r x y D T dValue tValue,exactTrace] at actual
  have monoBound : DegreeLE (-(monomial 2)) 2 := by
    have base : DegreeLE (monomial 2) 2 := degreeLE_ofPolynomial
      (by simp : ∀ t ∈ ([(2,1)] : Polynomial), t.1 ≤ 2)
    intro j hj
    rw [laurentCoefficient_neg,base j hj,Int.neg_zero]
  have bound : DegreeLE (basisFactor^7 * -(monomial 2)) 16 := (basisFactor_bound.pow 7).mul monoBound
  have zero := bound _ above
  omega

/-- In a unit-Jones candidate with five longer runs, the signed first-generator
prefix through run five is nonzero. -/
theorem squared_first_seven_unitJones_fiveLong_prefix_nonzero
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    a.signedCopies+c.signedCopies+e.signedCopies ≠ 0 := by
  intro zeroPrefix
  let s := b.signedCopies
  let P := s*(a.signedCopies+c.signedCopies)
  let D := s*d.signedCopies
  let T := s*(d.signedCopies+f.signedCopies)
  let E := s*e.signedCopies
  let z := a.signedCopies+c.signedCopies+e.signedCopies+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  have bounds := squared_first_seven_unitJones_fiveLong_remaining_second_fifth
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  have sShort : s=1 ∨ s= -1 := b.signedCopies_of_single_square (bounds 1)
  have eShort := e.signedCopies_of_single_square (bounds 4)
  have eUnit : E=1 ∨ E= -1 := by
    rcases sShort with hs | hs <;> rcases eShort with he' | he' <;> simp [E,hs,he']
  have square : s*s=1 := by rcases sShort with hs | hs <;> rw [hs] <;> decide
  have reflect (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have prefixZero : P+E=0 := by
    change s*(a.signedCopies+c.signedCopies)+s*e.signedCopies=0
    rw [← Int.mul_add,zeroPrefix,Int.mul_zero]
  have pValue : P= -E := by omega
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨zCases,_,_,word⟩ := fiveLongFifth_normalized false s a.signedCopies b.signedCopies
    c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z sShort rfl diff area rfl core
  change Z=0 ∨ Z=1 at zCases
  change fiveLongFifthRuns id false s Z P D T E = _ at word
  have shiftRecover : (if s=1 then Z else 1-Z)=s*shift s Z := by
    rcases sShort with hs | hs <;> simp [shift,hs] <;> omega
  have rawValues :
      [(false,s*(E*D)),(true,s),(false,s*(-E-E*D)),(true,s*D),(false,s*E),
        (true,s*(T-D)),(false,s*(1+T+shift s Z))] =
      [(false,a.signedCopies),(true,b.signedCopies),(false,c.signedCopies),(true,d.signedCopies),
        (false,e.signedCopies),(true,f.signedCopies),(false,g.signedCopies)] := by
    unfold fiveLongFifthRuns at word
    change [(false,s*(E*D-(P+E)*T)),(true,s*1),(false,s*(P-(E*D-(P+E)*T))),
      (true,s*D),(false,s*E),(true,s*(T-D)),(false,(if s=1 then Z else 1-Z)+s*(1+T-(P+E)))] = _ at word
    rw [prefixZero] at word
    simp only [Int.zero_mul,Int.sub_zero,pValue,Int.mul_one,shiftRecover] at word
    rw [Int.add_comm (1+T) (shift s Z),Int.mul_add]
    exact word
  have dLong : D ≤ -3 ∨ 3 ≤ D := d.scaled_signedCopies_long s sShort (bounds 3)
  have fValue : T-D=s*f.signedCopies := by dsimp [T,D]; rw [Int.mul_add]; omega
  have fLong : T-D ≤ -3 ∨ 3 ≤ T-D := by
    rw [fValue]
    exact f.scaled_signedCopies_long s sShort (bounds 5)
  have gValue : 1+T+shift s Z=s*g.signedCopies := by
    have lastValue := congrArg (fun ws : List (Bool × Int) => ws[6]!.2) rawValues
    change s*(1+T+shift s Z)=g.signedCopies at lastValue
    rw [← lastValue,reflect]
  have gLong : 1+T+shift s Z ≤ -3 ∨ 3 ≤ 1+T+shift s Z := by
    rw [gValue]
    exact g.scaled_signedCopies_long s sShort (bounds 6)
  have ⟨df,_,_⟩ := squared_first_seven_unitJones_fiveLong_fifth_profile
    v a b c d e f g ha hb hc hd he hf hg positive factor false bounds unit
  have normalizedProduct : D*(T-D)=d.signedCopies*f.signedCopies := by
    rw [fValue]
    change (s*d.signedCopies)*(s*f.signedCopies)=_
    calc
      _ = (s*s)*(d.signedCopies*f.signedCopies) := by ac_rfl
      _ = _ := by rw [square,Int.one_mul]
  have df' : D*(T-D)<0 := by rwa [normalizedProduct]
  let double (r : KernelRun) : KernelRun := {r with copies := 2*r.copies}
  have alt : Alternating (double a) [double b,double c,double d,double e,double f,double g] :=
    .next (by simp [double,ha,hb]) (.next (by simp [double,hb,hc])
      (.next (by simp [double,hc,hd]) (.next (by simp [double,hd,he])
        (.next (by simp [double,he,hf]) (.next (by simp [double,hf,hg]) .last)))))
  have doubledExponent (r : KernelRun) : (double r).sign.exponent*((double r).copies:Int)=2*r.signedCopies := by
    simp only [double,Int.natCast_mul,KernelRun.signedCopies]
    grind only
  have values : [double a,double b,double c,double d,double e,double f,double g].map
      (fun r => r.sign.exponent*(r.copies:Int)) =
      [2*s*(E*D),2*s,2*s*(-E-E*D),2*s*D,2*s*E,2*s*(T-D),2*s*(1+T+shift s Z)] := by
    have scaled := congrArg (List.map fun row : Bool × Int => 2*row.2) rawValues.symm
    simpa only [List.map_cons,List.map_nil,doubledExponent,Int.mul_assoc] using scaled
  have target := wordMatrix_trace_target _ (squaredKernel_standardTrace_of_unitJones v
    (kernelRunLetters [a,b,c,d,e,f,g]) factor unit)
  change trace (wordMatrix (squaredRunsSeed [a,b,c,d,e,f,g])) = _ at target
  rw [squaredRunsSeed_eq_kernelRunsSeed] at target
  exact trace_ne s Z E D T sShort zCases eUnit dLong fLong gLong df'
    (double a) (double b) (double c) (double d) (double e) (double f) (double g) ha alt values target

end Jones.TL₄.FoldKernelTransfer
