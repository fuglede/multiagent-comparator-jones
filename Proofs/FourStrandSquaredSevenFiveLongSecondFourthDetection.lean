import Proofs.FourStrandSquaredSevenFiveLongSeparatedDetection
import Proofs.FourStrandSquaredSevenFiveLongSecondFourthProfiles
import Proofs.FourStrandSquaredSevenFiveLongSecondFourthResidues

/-! Jones exclusion for single squares in the second and fourth positions. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

private def adjustedDifference (s z : Int) : Int := if s=1 then 1-z else z

private theorem normalized_data (a s c d e f g z : Int) (short : s=1 ∨ s= -1) (same : d=s)
    (difference : z=0 ∨ z=1)
    (area : a*s+(a+c)*d+(a+c+e)*f=0)
    (balance : a+c+e+g-(s+d+f)=z)
    (core : forwardSevenSecondCore id a s c d (a+c+e) f z=0) :
    let A := s*a
    let E := -(s*(a+c+e))-2
    let F := -(s*f)
    let Z := adjustedDifference s z
    (Z=0 ∨ Z=1) ∧
      fiveLongSeparatedSlope id E F Z*A*(A+(E+2)*F-1)+fiveLongSeparatedConstant id E F Z=0 ∧
      s*c = -(2*A+(E+2)*F) ∧ s*e = -(E+2)+A+(E+2)*F ∧
      List.ofFn (fiveLongSecondFourthExponents s E F Z A) = [a,s,c,d,e,f,g] := by
  subst d
  let x := a+c+e
  let A := s*a
  let E := -(s*x)-2
  let F := -(s*f)
  let Z := adjustedDifference s z
  have square : s*s=1 := by rcases short with rfl | rfl <;> decide
  have scale (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have scalePair (p q : Int) : (s*p)*(s*q)=p*q := by
    calc
      _ = (s*s)*(p*q) := by ac_rfl
      _ = p*q := by rw [square,Int.one_mul]
  have eEq : E+2 = -(s*x) := by dsimp only [E]; omega
  have xEq : -(E+2) = s*x := by rw [eEq,Int.neg_neg]
  have hEq : (E+2)*F = x*f := by rw [eEq]; simp only [F,Int.neg_mul_neg,scalePair]
  have cValue : s*c = -(2*A+(E+2)*F) := by
    rw [hEq]
    dsimp only [A]
    rw [Int.mul_comm s c,Int.mul_comm s a]
    change a*s+(a+c)*s+x*f=0 at area
    rw [Int.add_mul] at area
    omega
  have normCore : forwardSevenSecondCore id A 1 (-(2*A+(E+2)*F)) 1 (-(E+2)) (-F) (1-Z) = 0 := by
    rw [← cValue,xEq,show -F = s*f by simp [F]]
    rcases short with rfl | rfl
    · have recover : 1-(1-z)=z := by omega
      simpa [A,x,Z,adjustedDifference,recover] using core
    · have flipped := (forwardSevenSecondCore_negate a (-1) c (-1) x f z).trans core
      simpa [A,x,Z,adjustedDifference] using flipped
  have quadratic := fiveLongSecondFourthTransform A E F Z
  change forwardSevenSecondCore id A 1 (-(2*A+(E+2)*F)) 1 (-(E+2)) (-F) (1-Z) =
    fiveLongSeparatedSlope id E F Z*A*(A+(E+2)*F-1)+fiveLongSeparatedConstant id E F Z at quadratic
  rw [normCore] at quadratic
  have zCases : Z=0 ∨ Z=1 := by
    rcases short with rfl | rfl <;> simp [Z,adjustedDifference] <;> omega
  have eValue : s*e = -(E+2)-A-s*c := by
    rw [xEq]
    simp only [x,A,Int.mul_add]
    omega
  have zRecover : (if s=1 then 1-Z else Z) = z := by
    rcases short with rfl | rfl <;> simp [Z,adjustedDifference] <;> omega
  have terminal : (if s=1 then 1-Z else Z)+s*(2-F-(-(E+2))) = g := by
    have rescale : s*(2-F-(-(E+2))) = s+s+f-x := by
      rw [xEq]
      simp only [F,Int.mul_sub,Int.sub_neg,Int.mul_add,scale]
      omega
    rw [zRecover,rescale]
    change x+g-(s+s+f)=z at balance
    omega
  refine ⟨zCases,quadratic.symm,cValue,?_,?_⟩
  · have linear (x a h : Int) : x-a-(-(2*a+h)) = x+a+h := by omega
    exact eValue.trans (cValue ▸ linear (-(E+2)) A ((E+2)*F))
  · change [s*A,s,s*(-(2*A+(E+2)*F)),s,s*(-(E+2)-A-(-(2*A+(E+2)*F))),-s*F,
      (if s=1 then 1-Z else Z)+s*(2-F-(-(E+2)))] = [a,s,c,s,e,f,g]
    rw [← cValue,← eValue,terminal]
    simp only [A,F,scale,Int.neg_mul_neg]

/-- A seven-run seed with five longer runs cannot have unit Jones
if the two single squares occupy the second and fourth positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_second_fourth
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 1 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := b.signedCopies
  let x := a.signedCopies+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(s+d.signedCopies+f.signedCopies)
  let A := s*a.signedCopies
  let E := -(s*x)-2
  let F := -(s*f.signedCopies)
  let Z := adjustedDifference s z
  let w := fiveLongSecondFourthExponents s E F Z A
  have shortB : s=1 ∨ s= -1 := b.signedCopies_of_single_square (bounds 1)
  have shortD : d.signedCopies=1 ∨ d.signedCopies= -1 := d.signedCopies_of_single_square (bounds 3)
  have capUnit (n : Int) (short : n=1 ∨ n= -1) : capSquaredExponent 3 n = n := by
    rcases short with rfl | rfl <;> decide
  have survived := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor 1 3 bounds unit
  have capSame := List.all_eq_true.mp sevenFiveLongPairSurvivors_one_three_sameSign _ survived
  change (capSquaredExponent 3 s == capSquaredExponent 3 d.signedCopies) = true at capSame
  rw [capUnit _ shortB,capUnit _ shortD] at capSame
  have same : d.signedCopies = s := (beq_iff_eq.mp capSame).symm
  have ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨normDiff,root,cValue,eValue,exponents⟩ := normalized_data a.signedCopies s c.signedCopies d.signedCopies
    e.signedCopies f.signedCopies g.signedCopies z shortB same difference area rfl core
  have aLong : 3 ≤ a.copies := bounds 0
  have cLong : 3 ≤ c.copies := bounds 2
  have eLong : 3 ≤ e.copies := bounds 4
  have fLong : 3 ≤ f.copies := bounds 5
  have gLong : 3 ≤ g.copies := bounds 6
  have aNorm := a.scaled_signedCopies_long s shortB aLong
  have cNorm := c.scaled_signedCopies_long s shortB cLong
  have eNorm := e.scaled_signedCopies_long s shortB eLong
  rw [cValue] at cNorm
  rw [eValue] at eNorm
  have fNorm : F ≤ -3 ∨ 3 ≤ F := by
    have scaled := f.scaled_signedCopies_long s shortB fLong
    dsimp only [F]
    omega
  have rootCases := fiveLongSecondFourth_root_cases E F Z A fNorm normDiff aNorm cNorm eNorm root
  have long : fiveLongSecondFourthLong w = true := by
    have entries := exponents
    change [w 0,w 1,w 2,w 3,w 4,w 5,w 6]=
      [a.signedCopies,b.signedCopies,c.signedCopies,d.signedCopies,e.signedCopies,f.signedCopies,g.signedCopies] at entries
    simp only [List.cons.injEq,and_true] at entries
    obtain ⟨aW,_,cW,_,eW,fW,gW⟩ := entries
    simp [fiveLongSecondFourthLong,aW,cW,eW,fW,gW,aLong,cLong,eLong,fLong,gLong]
  have rejected := fiveLongSecondFourth_trace_rejects_root s E F Z A shortB normDiff fNorm rootCases root long
  have required := sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w exponents
    ha hb hc hd he hf hg positive factor unit
  have trace := (Bool.and_eq_true_iff.mp (sevenSquaredTraceTests_of_necessary required)).2
  change sevenSquaredTraceTest65537 w = true at trace
  rw [sevenSquaredTraceTest65537Table_eq] at rejected
  exact Bool.noConfusion (trace.symm.trans rejected)

private theorem reflected_second_fourth_excluded
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 2 ∨ k = 4 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    False := by
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  have boundsSwapped (k : Fin 7) : let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 4 ∨ k = 2 then r.copies = 1 else 3 ≤ r.copies := by
    simpa only [or_comm] using bounds k
  exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_second_fourth
    seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
    (sevenSquaredPrefixReflection_fiveLong_bounds a b c d e f g 4 2 boundsSwapped) reflectedUnit

/-- Representatives after the second-fourth exclusion. -/
def sevenFiveLongRemainingAfterSecondFourth : List (Fin 7 × Fin 7) :=
  sevenFiveLongRemainingAfterSeparated.erase (1,3)

/-- Three position representatives remain with five longer runs. -/
theorem squared_first_seven_unitJones_fiveLong_remaining_after_second_fourth
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length = 5)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    ∃ i j : Fin 7,
      (∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
        if k = i ∨ k = j then r.copies = 1 else 3 ≤ r.copies) ∧
      ((i,j) ∈ sevenFiveLongRemainingAfterSecondFourth ∨
        (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ∈ sevenFiveLongRemainingAfterSecondFourth) := by
  obtain ⟨i,j,bounds,representative⟩ := squared_first_seven_unitJones_fiveLong_remaining_after_first_third
    v a b c d e f g ha hb hc hd he hf hg positive count factor unit
  have originalDistinct : (i,j) ≠ ((1,3) : Fin 7 × Fin 7) := by
    intro same
    have second : i = 1 := congrArg Prod.fst same
    have fourth : j = 3 := congrArg Prod.snd same
    subst i
    subst j
    exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_second_fourth
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have reflectedDistinct :
      (sevenSquaredPrefixReflection j,sevenSquaredPrefixReflection i) ≠ ((1,3) : Fin 7 × Fin 7) := by
    intro same
    have jEq : sevenSquaredPrefixReflection j = 1 := congrArg Prod.fst same
    have iEq : sevenSquaredPrefixReflection i = 3 := congrArg Prod.snd same
    have fifth : j = sevenSquaredPrefixReflection 1 := by
      simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection jEq
    have third : i = sevenSquaredPrefixReflection 3 := by
      simpa only [sevenSquaredPrefixReflection_involutive] using congrArg sevenSquaredPrefixReflection iEq
    change j = 4 at fifth
    change i = 2 at third
    subst i
    subst j
    exact reflected_second_fourth_excluded v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  refine ⟨i,j,bounds,?_⟩
  rcases representative with original | reflected
  · exact Or.inl ((List.mem_erase_of_ne originalDistinct).mpr original)
  · exact Or.inr ((List.mem_erase_of_ne reflectedDistinct).mpr reflected)

end Jones.TL₄.FoldKernelTransfer
