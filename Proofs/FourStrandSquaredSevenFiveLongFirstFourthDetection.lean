import Proofs.FourStrandSquaredSevenFiveLongSecondFourthDetection
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthProfiles
import Proofs.FourStrandSquaredSevenFiveLongFirstFourthOpposite

/-! Jones exclusion for opposite signs at the first-fourth unit positions. -/

namespace Jones.TL₄.FoldKernelTransfer

open Lean.Grind

private def normalizeDifference (s z : Int) : Int := if s=1 then z else 1-z

private theorem normalized_data (s b c d e f g z : Int) (short : s=1 ∨ s= -1) (opposite : d= -s)
    (difference : z=0 ∨ z=1) (signs : 0 < b*c)
    (area : s*b+(s+c)*d+(s+c+e)*f=0)
    (balance : s+c+e+g-(b+d+f)=z)
    (core : forwardSevenSecondCore id s b c d (s+c+e) f z=0) :
    let E := s*(s+c+e)-2
    let F := s*f
    let N := -(s*c)
    let Z := normalizeDifference s z
    (Z=0 ∨ Z=1) ∧ 0 < (1-N-(E+2)*F)*(-N) ∧
      fiveLongSeparatedSlope id E F Z*N*(N+(E+2)*F-1)+fiveLongSeparatedConstant id E F Z=0 ∧
      List.ofFn (fiveLongFirstFourthOppositeExponents s E F Z N) = [s,b,c,d,e,f,g] := by
  subst d
  let x := s+c+e
  let B := s*b
  let E := s*x-2
  let F := s*f
  let N := -(s*c)
  let Z := normalizeDifference s z
  have square : s*s=1 := by rcases short with rfl | rfl <;> decide
  have scale (n : Int) : s*(s*n)=n := by rw [← Int.mul_assoc,square,Int.one_mul]
  have scalePair (p q : Int) : (s*p)*(s*q)=p*q := by
    calc
      _ = (s*s)*(p*q) := by ac_rfl
      _ = p*q := by rw [square,Int.one_mul]
  have xEq : E+2=s*x := by dsimp only [E]; omega
  have hEq : (E+2)*F=x*f := by rw [xEq]; exact scalePair x f
  have cValue : -N=s*c := Int.neg_neg _
  have bValue : B=1-N-(E+2)*F := by
    have cross : (s+c)*(-s) = -(1+s*c) := by
      rw [Int.mul_neg,Int.add_mul,square,Int.mul_comm c s]
    change B+(s+c)*(-s)+x*f=0 at area
    rw [cross] at area
    rw [hEq,show N=-(s*c) from rfl]
    omega
  have normCore : forwardSevenSecondCore id 1 B (-N) (-1) (E+2) F Z=0 := by
    rw [cValue,xEq]
    rcases short with rfl | rfl
    · simpa [B,x,F,Z,normalizeDifference] using core
    · have flipped := (forwardSevenSecondCore_negate (-1) b c 1 x f z).trans core
      simpa [B,x,F,Z,normalizeDifference] using flipped
  have quadratic := fiveLongFirstFourthOppositeTransform N E F Z
  change forwardSevenSecondCore id 1 (1-N-(E+2)*F) (-N) (-1) (E+2) F Z =
    fiveLongSeparatedSlope id E F Z*N*(N+(E+2)*F-1)+fiveLongSeparatedConstant id E F Z at quadratic
  rw [← bValue,normCore] at quadratic
  have zCases : Z=0 ∨ Z=1 := by
    rcases short with rfl | rfl <;> simp [Z,normalizeDifference] <;> omega
  have normSigns : 0 < (1-N-(E+2)*F)*(-N) := by
    rw [← bValue,cValue]
    exact (scalePair b c).symm ▸ signs
  have zRecover : (if s=1 then Z else 1-Z)=z := by
    rcases short with rfl | rfl <;> simp [Z,normalizeDifference] <;> omega
  have terminal : (if s=1 then Z else 1-Z)+s*(B-1+F-(E+2))=g := by
    have rescale : s*(B-1+F-(E+2))=b-s+f-x := by
      rw [xEq]
      simp only [Int.mul_add,Int.mul_sub,Int.mul_one,B,F,scale]
    rw [zRecover,rescale]
    change x+g-(b+-s+f)=z at balance
    omega
  have fifth : s*((E+2)-1-(-N))=e := by
    rw [xEq,cValue]
    simp only [Int.mul_sub,Int.mul_one,scale,x]
    omega
  refine ⟨zCases,normSigns,quadratic.symm,?_⟩
  change [s,s*(1+-N-(E+2)*F),s*(-N),-s,s*((E+2)-1-(-N)),s*F,
    (if s=1 then Z else 1-Z)+s*((1+-N-(E+2)*F)-1+F-(E+2))] = [s,b,c,-s,e,f,g]
  rw [show 1+-N-(E+2)*F=1-N-(E+2)*F by omega,← bValue,terminal,fifth,cValue]
  simp only [B,F,scale]

private theorem cap_unit (n : Int) (short : n=1 ∨ n= -1) : capSquaredExponent 3 n=n := by
  rcases short with rfl | rfl <;> decide

private theorem mul_pos_of_same_sign (b c : Int) (nonzeroB : b ≠ 0) (same : b.sign=c.sign) :
    0 < b*c := by
  by_cases bNegative : b < 0
  · have cNegative := Int.neg_of_sign_eq_neg_one (same.symm.trans (Int.sign_eq_neg_one_of_neg bNegative))
    exact Int.mul_pos_of_neg_of_neg bNegative cNegative
  · have bPositive : 0 < b := by omega
    have cPositive := Int.pos_of_sign_eq_one (same.symm.trans (Int.sign_eq_one_of_pos bPositive))
    exact Int.mul_pos bPositive cPositive

/-- Opposite single squares in positions one and four exclude unit Jones
when the other five alternating runs are longer than two squares. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fourth_opposite
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies)
    (opposite : d.signedCopies = -a.signedCopies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := a.signedCopies
  let x := s+c.signedCopies+e.signedCopies
  let z := x+g.signedCopies-(b.signedCopies+d.signedCopies+f.signedCopies)
  let E := s*x-2
  let F := s*f.signedCopies
  let N := -(s*c.signedCopies)
  let Z := normalizeDifference s z
  let w := fiveLongFirstFourthOppositeExponents s E F Z N
  have shortA : s=1 ∨ s= -1 := a.signedCopies_of_single_square (bounds 0)
  have shortD : d.signedCopies=1 ∨ d.signedCopies= -1 := d.signedCopies_of_single_square (bounds 3)
  have survived := sevenFiveLongPairSurvivors_mem_of_unitJones v a b c d e f g
    ha hb hc hd he hf hg positive factor 0 3 bounds unit
  have capSigns := List.all_eq_true.mp sevenFiveLongPairSurvivors_zero_three_opposite _ survived
  change ((capSquaredExponent 3 s != -capSquaredExponent 3 d.signedCopies) ||
    ((capSquaredExponent 3 b.signedCopies).sign == (capSquaredExponent 3 c.signedCopies).sign)) = true at capSigns
  rw [cap_unit _ shortA,cap_unit _ shortD,opposite,Int.neg_neg] at capSigns
  have signs : b.signedCopies.sign=c.signedCopies.sign := by
    simpa [s,capSquaredExponent_sign 3 (by decide : 0 < (3 : Nat))] using capSigns
  have product := mul_pos_of_same_sign b.signedCopies c.signedCopies
    (b.signedCopies_ne_zero (positive b (by simp))) signs
  have ⟨area,difference⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨normDiff,normSigns,root,exponents⟩ := normalized_data s b.signedCopies c.signedCopies d.signedCopies
    e.signedCopies f.signedCopies g.signedCopies z shortA opposite difference product area rfl core
  have fLong := f.scaled_signedCopies_long s shortA (bounds 5)
  have rejected := fiveLongFirstFourthOpposite_trace_rejects_root s E F Z N shortA normDiff fLong normSigns root
  have required := sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w exponents
    ha hb hc hd he hf hg positive factor unit
  have trace := (Bool.and_eq_true_iff.mp (sevenSquaredTraceTests_of_necessary required)).2
  change sevenSquaredTraceTest65537 w = true at trace
  rw [sevenSquaredTraceTest65537Table_eq] at rejected
  exact Bool.noConfusion (trace.symm.trans rejected)

/-- Any five-longer-run unit-Jones candidate with single squares in
positions one and four has equal signed exponents at those positions. -/
theorem squared_first_seven_unitJones_fiveLong_first_fourth_sameSign
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 0 ∨ k = 3 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    d.signedCopies = a.signedCopies := by
  have sa := a.signedCopies_of_single_square (bounds 0)
  have sd := d.signedCopies_of_single_square (bounds 3)
  by_cases same : d.signedCopies = a.signedCopies
  · exact same
  · have opposite : d.signedCopies = -a.signedCopies := by omega
    exact False.elim (normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong_first_fourth_opposite
      v a b c d e f g ha hb hc hd he hf hg positive factor bounds opposite unit)

/-- Prefix duality imposes the same sign condition in positions three and six. -/
theorem squared_first_seven_unitJones_fiveLong_third_sixth_sameSign
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 2 ∨ k = 5 then r.copies = 1 else 3 ≤ r.copies)
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    f.signedCopies = c.signedCopies := by
  let seed := squaredRunsSeed [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual,g]
  have reflectedUnit := squared_first_seven_unitJones_dual_prefix v a b c d e f g hg factor unit
  have boundsSwapped (k : Fin 7) : let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k = 5 ∨ k = 2 then r.copies = 1 else 3 ≤ r.copies := by
    simpa only [or_comm] using bounds k
  have same := squared_first_seven_unitJones_fiveLong_first_fourth_sameSign
    seed f.dual e.dual d.dual c.dual b.dual a.dual g
    (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
    (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha]) hg
    (sevenSquaredPrefixReflection_positive a b c d e f g positive) rfl
    (sevenSquaredPrefixReflection_fiveLong_bounds a b c d e f g 5 2 boundsSwapped) reflectedUnit
  simp only [KernelRun.dual_signedCopies] at same
  omega

end Jones.TL₄.FoldKernelTransfer
