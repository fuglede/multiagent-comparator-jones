import Proofs.FourStrandSquaredSevenFourLongShortTerminalCertificate
import Proofs.FourStrandSquaredSevenFourLongShortTerminalProfile
import Proofs.FourStrandSquaredSevenFiveLongSecondFifth

/-! The second and third derivatives exclude the short terminal configuration. -/

namespace Jones.TL₄.FoldKernelTransfer.FourLongShortTerminal

open HornerPolynomial

@[simp] private theorem eval_fourthVariable (d : Int) : fourthVariable.eval d=d := by
  change 0+d*(1+d*0)=d
  simp

private theorem eval_secondPolynomial (p d t e z : Int) :
    (secondPolynomial p t e z).eval d=fiveLongFifthCore id false p d t e z := by
  simp [secondPolynomial,fiveLongFifthCore,fiveLongFifthInitial,forwardSevenSecondCore]

private theorem eval_thirdPolynomial (s p d t e z : Int) :
    (thirdPolynomial s p t e z).eval d=ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p d t e) := by
  unfold thirdPolynomial
  rw [ThirdTraceJet.map_traceThird (HornerPolynomial.eval d) const id (eval_const d) (eval_add d)
    (eval_sub d) (eval_mul d)]
  simp [fiveLongFifthRuns,fiveLongFifthInitial]

private theorem mem_centered (radius : Nat) (d : Int) (within : d.natAbs < radius) : d ∈ centered radius := by
  let index := (d+(radius:Int)-1).toNat
  have value : Int.ofNat index=d+(radius:Int)-1 := by dsimp [index]; omega
  apply List.mem_map.mpr
  refine ⟨index,List.mem_range.mpr (by omega),?_⟩
  change Int.ofNat index+1-(radius:Int)=d
  omega

private theorem excludeRoots_sound (s z p e t d : Int) (radius : Nat) (within : d.natAbs < radius)
    (cert : excludeRoots s z p e t radius=true) (valid : longSigns p d t e=true)
    (secondZero : fiveLongFifthCore id false p d t e z=0)
    (thirdZero : ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p d t e)=0) : False := by
  have tested := List.all_eq_true.mp cert d (mem_centered radius d within)
  simp [valid,secondZero,thirdZero] at tested

attribute [local irreducible] secondPolynomial thirdPolynomial excludeRoots
  fiveLongFifthCore ThirdTraceJet.traceThird

private theorem checkRow_sound (s z p e t d : Int)
    (cert : checkRow s z p e t=true) (region : allowed p t e z=true)
    (valid : longSigns p d t e=true)
    (secondZero : fiveLongFifthCore id false p d t e z=0)
    (thirdZero : ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p d t e)=0) : False := by
  have secondRoot := (eval_secondPolynomial p d t e z).trans secondZero
  have thirdRoot := (eval_thirdPolynomial s p d t e z).trans thirdZero
  have reject (radius : Nat) (within : d.natAbs < radius) (cert : excludeRoots s z p e t radius=true) :=
    excludeRoots_sound s z p e t d radius within cert valid secondZero thirdZero
  simp only [checkRow,region,Bool.not_true,Bool.false_eq_true,ite_false] at cert
  by_cases small : (secondPolynomial p t e z).leadingDominates 16 = true
  · rw [ite_eq_left small] at cert
    exact reject 16 (natAbs_lt_of_leadingDominates small secondRoot) cert
  rw [ite_eq_right small] at cert
  by_cases large : (secondPolynomial p t e z).leadingDominates 64 = true
  · rw [ite_eq_left large] at cert
    exact reject 64 (natAbs_lt_of_leadingDominates large secondRoot) cert
  rw [ite_eq_right large] at cert
  obtain ⟨third,exclude⟩ := Bool.and_eq_true_iff.mp cert
  exact reject 16 (natAbs_lt_of_leadingDominates third thirdRoot) exclude

private theorem terminal_row (s z e g p d t : Int) (diff : z=0 ∨ z=1)
    (short : e=1 ∨ e= -1) (gShort : g ∈ ([-2,-1,1,2] : List Int))
    (pValue : p=prefixSum s z e g t)
    (valid : longSigns p d t e=true) (core : fiveLongFifthCore id false p d t e z=0) :
    allowed p t e z=true ∧ (-8 ≤ t ∧ t ≤ 4) := by
  let a := e*d-(p+e)*t
  have signs : (((((3 ≤ a.natAbs ∧ 3 ≤ (p-a).natAbs) ∧ 3 ≤ d.natAbs) ∧ 3 ≤ (t-d).natAbs) ∧
    a*(p-a)<0) ∧ d*(t-d)<0) ∧ (a*d).sign=e := by
    simpa [longSigns,a,Bool.and_eq_true] using valid
  have ad : if e=1 then 0 < (e*d-(p+e)*t)*d else (e*d-(p+e)*t)*d<0 := by
    rcases short with rfl | rfl
    · exact Int.pos_of_sign_eq_one signs.2
    · exact Int.neg_of_sign_eq_neg_one signs.2
  have dLong : d ≤ -3 ∨ 3 ≤ d := by have := signs.1.1.1.1.2; omega
  have fLong : t-d ≤ -3 ∨ 3 ≤ t-d := by have := signs.1.1.1.2; omega
  have aLong : e*d-(p+e)*t ≤ -3 ∨ 3 ≤ e*d-(p+e)*t := by
    have := signs.1.1.1.1.1.1
    dsimp [a] at this
    omega
  have cases : (-3 ≤ p ∧ p ≤ 1) ∨ t=0 ∨
      (if e=1 then t= -1 ∨ t=1 ∨ t= -3 else t=1 ∨ (t=2 ∧ z=1 ∧ p ≤ -4)) := by
    by_cases central : -3 ≤ p ∧ p ≤ 1
    · exact .inl central
    by_cases zero : t=0
    · exact .inr (.inl zero)
    exact .inr (.inr (fiveLongSecondFifth_sum_cases p d t e z (by omega) short diff zero
      dLong fLong aLong signs.1.2 ad core))
  have gBound : -2 ≤ g ∧ g ≤ 2 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at gShort
    omega
  have shiftBound : -1 ≤ SecondFifth.shift s z ∧ SecondFifth.shift s z ≤ 1 := by
    unfold SecondFifth.shift
    split <;> omega
  constructor
  · unfold allowed
    by_cases same : e=1 <;> simp [same] at cases ⊢ <;> omega
  · unfold prefixSum at pValue
    by_cases same : e=1 <;> simp [same] at cases <;> omega

private theorem shift_recover (s z : Int) (sign : s=1 ∨ s= -1) :
    (if s=1 then z else 1-z)=s*SecondFifth.shift s z := by
  rcases sign with rfl | rfl <;> simp [SecondFifth.shift] <;> omega

/-- The second, fifth, and seventh positions cannot be the three short
runs of a unit-Jones candidate. -/
theorem _root_.Jones.TL₄.FoldKernelTransfer.normalized_fifthPower_not_unitJones_of_seven_squared_fourLong_second_fifth_terminal
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (bounds : ∀ k : Fin 7, let r := (#v[a,b,c,d,e,f,g])[k.val]
      if k ∈ ([1,4,6] : List (Fin 7)) then r.copies ≤ 2 else 3 ≤ r.copies) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let s := b.signedCopies
  let P := s*(a.signedCopies+c.signedCopies)
  let D := s*d.signedCopies
  let T := s*(d.signedCopies+f.signedCopies)
  let E := s*e.signedCopies
  let G := s*g.signedCopies
  let z := a.signedCopies+c.signedCopies+e.signedCopies+g.signedCopies-
    (b.signedCopies+d.signedCopies+f.signedCopies)
  let Z := if s=1 then z else 1-z
  let A := E*D-(P+E)*T
  let C := P-A
  let F := T-D
  have ⟨bOne,eOne,ac,df,eSign⟩ := squared_first_seven_unitJones_fourLong_second_fifth_terminal_profile
    v a b c d e f g ha hb hc hd he hf hg positive factor bounds unit
  have sign : s=1 ∨ s= -1 := b.signedCopies_of_single_square bOne
  have eUnits := e.signedCopies_of_single_square eOne
  have eShort : E=1 ∨ E= -1 := by
    rcases sign with hs | hs <;> rcases eUnits with he' | he' <;> simp [E,hs,he']
  have square : s*s=1 := by rcases sign with hs | hs <;> simp [hs]
  have absS : s.natAbs=1 := by rcases sign with hs | hs <;> rw [hs] <;> decide
  have absScaled (r : KernelRun) : (s*r.signedCopies).natAbs=r.copies := by
    rw [Int.natAbs_mul,absS,Nat.one_mul,r.signedCopies_natAbs]
  have scalePair (n m : Int) : (s*n)*(s*m)=n*m := by
    rw [show (s*n)*(s*m)=(s*s)*(n*m) by ac_rfl,square,Int.one_mul]
  have gShort : G ∈ ([-2,-1,1,2] : List Int) := by
    have minG := positive g (by simp)
    have maxG : g.copies ≤ 2 := bounds 6
    have absG : G.natAbs=g.copies := absScaled g
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    omega
  have ⟨area,diff⟩ := squared_first_seven_run_moments v a b c d e f g ha hb hc hd he hf hg factor unit
  have core := squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have ⟨diffCases,initial,secondZero,word⟩ := fiveLongFifth_normalized false s a.signedCopies b.signedCopies
    c.signedCopies d.signedCopies e.signedCopies f.signedCopies g.signedCopies z sign rfl diff area rfl core
  change Z=0 ∨ Z=1 at diffCases
  change fiveLongFifthCore id false P D T E Z=0 at secondZero
  change fiveLongFifthRuns id false s Z P D T E = _ at word
  have aValue : A=s*a.signedCopies := congrArg Prod.fst initial
  have cValue : C=s*c.signedCopies := by
    change P-A=s*c.signedCopies
    rw [aValue]
    change s*(a.signedCopies+c.signedCopies)-s*a.signedCopies=s*c.signedCopies
    rw [Int.mul_add]
    omega
  have fValue : F=s*f.signedCopies := by
    change s*(d.signedCopies+f.signedCopies)-s*d.signedCopies=s*f.signedCopies
    rw [Int.mul_add]
    omega
  have pValue : P=prefixSum s Z E G T := by
    have terminal := congrArg (fun ws : List (Bool × Int) => ws[6]!.2) word
    change (if s=1 then Z else 1-Z)+s*(1+T-(P+E))=g.signedCopies at terminal
    rw [shift_recover s Z sign] at terminal
    have scaled := congrArg (s*·) terminal
    rw [Int.mul_add,← Int.mul_assoc s s,← Int.mul_assoc s s,square,Int.one_mul,Int.one_mul] at scaled
    change SecondFifth.shift s Z+(1+T-(P+E))=G at scaled
    unfold prefixSum
    omega
  have eSignValue (n : Int) (h : n=1 ∨ n= -1) : n.sign=n := by rcases h with rfl | rfl <;> decide
  have ad : (A*D).sign=E := by
    change e.signedCopies.sign=a.signedCopies.sign*s.sign*d.signedCopies.sign at eSign
    rw [eSignValue _ eUnits,eSignValue _ sign] at eSign
    rw [aValue]
    change ((s*a.signedCopies)*(s*d.signedCopies)).sign=s*e.signedCopies
    rw [scalePair,Int.sign_mul,eSign,show
      s*(a.signedCopies.sign*s*d.signedCopies.sign)=(s*s)*(a.signedCopies.sign*d.signedCopies.sign) by
        ac_rfl,square,Int.one_mul]
  have aLong : 3 ≤ A.natAbs := by rw [aValue,absScaled]; exact bounds 0
  have cLong : 3 ≤ C.natAbs := by rw [cValue,absScaled]; exact bounds 2
  have dLong : 3 ≤ D.natAbs := by rw [absScaled]; exact bounds 3
  have fLong : 3 ≤ F.natAbs := by rw [fValue,absScaled]; exact bounds 5
  have ac' : A*C<0 := by rwa [aValue,cValue,scalePair]
  have df' : D*F<0 := by rw [fValue]; change (s*d.signedCopies)*(s*f.signedCopies)<0; rwa [scalePair]
  have valid : longSigns P D T E=true := by
    simp [longSigns,A,C,F,aLong,cLong,dLong,fLong,ac',df',ad]
  have ⟨region,range⟩ := terminal_row s Z E G P D T diffCases eShort gShort pValue valid secondZero
  have check := row_checked s Z E G T sign diffCases eShort gShort range
  rw [← pValue] at check
  have thirdZero := signedSquaredRunThirdScaled_of_unitJones v [a,b,c,d,e,f,g] factor unit
  have listed : [a,b,c,d,e,f,g].map (fun r => (r.second,r.signedCopies)) =
      fiveLongFifthRuns id false s Z P D T E := by
    rw [word]
    simp [ha,hb,hc,hd,he,hf,hg]
  rw [listed,signedSquaredRunThirdScaled_eq_transfer] at thirdZero
  exact checkRow_sound s Z P E T D check region valid secondZero thirdZero

end Jones.TL₄.FoldKernelTransfer.FourLongShortTerminal
