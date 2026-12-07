import Proofs.FourStrandSquaredSevenFiveLongSecondFifthCertificate
import Proofs.FourStrandSquaredSevenFiveLongSecondFifthReflection
import Proofs.FourStrandSquaredSevenSixLongDetection

/-! Exclude seven squared runs with exactly five longer runs. -/

namespace Jones.TL₄.FoldKernelTransfer.SecondFifth

open AffineLaurent IntegerSignPolynomial SparseLaurent LaurentCornerMatrix Lean.Grind
attribute [local instance] Lean.Grind.Ring.intCast

private theorem eval_secondPoly (p e z : Int) (d t : Exponent) (x y : Int) :
    (secondPoly p e z d t).eval (valuation x y) =
      fiveLongFifthCore id false p (d.degree x y) (t.degree x y) e z := by
  simp [secondPoly,fiveLongFifthCore,fiveLongFifthInitial,forwardSevenSecondCore]

private theorem eval_thirdPoly (s z p e : Int) (d t : Exponent) (x y : Int) :
    (thirdPoly s z p e d t).eval (valuation x y) =
      ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p (d.degree x y) (t.degree x y) e) := by
  unfold thirdPoly
  let v := valuation x y
  rw [ThirdTraceJet.map_traceThird (eval v) const id (eval_const v) (eval_add v) (eval_sub v) (eval_mul v)]
  simp [v,fiveLongFifthRuns,fiveLongFifthInitial]

private theorem hasSign_sound (f : IntegerSignPolynomial) (cert : hasSign f=true)
    (x y : Int) (nx : 0 ≤ x) (ny : 0 ≤ y) : f.eval (valuation x y) ≠ 0 := by
  intro zero
  have vpos (i : Nat) : 0 ≤ valuation x y i := by
    unfold valuation
    split <;> assumption
  rcases Bool.or_eq_true_iff.mp cert with pos | neg
  · have positive := eval_pos_of_positive (valuation x y) vpos f pos
    omega
  · have positive := eval_pos_of_positive (valuation x y) vpos _ neg
    rw [eval_neg,zero,Int.neg_zero] at positive
    omega

private theorem derivativeCheck_sound (s z p e : Int) (d t : Exponent) (x y : Int)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (cert : derivativeCheck s z p e d t=true)
    (secondZero : fiveLongFifthCore id false p (d.degree x y) (t.degree x y) e z=0)
    (thirdZero : ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p (d.degree x y) (t.degree x y) e)=0) :
    False := by
  rcases Bool.or_eq_true_iff.mp cert with second | third
  · exact hasSign_sound _ second x y nx ny ((eval_secondPoly p e z d t x y).trans secondZero)
  · exact hasSign_sound _ third x y nx ny ((eval_thirdPoly s z p e d t x y).trans thirdZero)

private theorem degree_atZero (a : Exponent) (x : Int) :
    (atZero a).degree x 0=a.degree x 0 := by simp [atZero,Exponent.degree]

private theorem degree_atSuccessor (a : Exponent) (x y : Int) :
    (atSuccessor a).degree x (y-1)=a.degree x y := by
  simp only [atSuccessor,Exponent.degree,Int.mul_sub,Int.mul_one]
  omega

private theorem derivatives_sound (s z p e : Int) (d t : Exponent) (x y : Int)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (cert : derivatives s z p e d t=true)
    (secondZero : fiveLongFifthCore id false p (d.degree x y) (t.degree x y) e z=0)
    (thirdZero : ThirdTraceJet.traceThird id (fiveLongFifthRuns id false s z p (d.degree x y) (t.degree x y) e)=0) :
    False := by
  rcases Bool.or_eq_true_iff.mp cert with direct | split
  · exact derivativeCheck_sound s z p e d t x y nx ny direct secondZero thirdZero
  obtain ⟨zero,positive⟩ := Bool.and_eq_true_iff.mp split
  by_cases zeroSlack : y=0
  · subst y
    exact derivativeCheck_sound s z p e (atZero d) (atZero t) x 0 nx (by omega) zero
      (by rw [degree_atZero,degree_atZero]; exact secondZero)
      (by rw [degree_atZero,degree_atZero]; exact thirdZero)
  · exact derivativeCheck_sound s z p e (atSuccessor d) (atSuccessor t) x (y-1) nx (by omega) positive
      (by rw [degree_atSuccessor,degree_atSuccessor]; exact secondZero)
      (by rw [degree_atSuccessor,degree_atSuccessor]; exact thirdZero)

private theorem leadingCheck_sound (terms : Terms) (high : Exponent) (base x y : Int)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (cert : leadingCheck base terms high=true)
    (bound : DegreeLE (specialize x y terms) base) : False := by
  change (0 ≤ high.first && 0 ≤ high.second && base < high.constant &&
    strictlyBelow terms high && (coefficientAt terms high != 0))=true at cert
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at cert
  obtain ⟨⟨⟨⟨first,second⟩,highConstant⟩,below⟩,coeff⟩ := cert
  have degree : base < high.degree x y := by
    have := Int.mul_nonneg first nx
    have := Int.mul_nonneg second ny
    unfold Exponent.degree
    omega
  have zero := bound _ degree
  rw [specialize_leading_coefficient x y _ _ nx ny below] at zero
  exact coeff zero

private theorem laurentCheck_sound (s z p e : Int) (d t : Exponent) (x y : Int)
    (nx : 0 ≤ x) (ny : 0 ≤ y) (cert : laurentCheck s z p e d t=true)
    (target : specialize x y (traceTerms s z p e d t) = basisFactor^7 * -(monomial 2)) : False := by
  have monoBound (n : Int) : DegreeLE (-(monomial n)) n := by
    have base : DegreeLE (monomial n) n := degreeLE_ofPolynomial (by simp : ∀ a ∈ ([(n,1)] : Polynomial), a.1 ≤ n)
    intro j hj
    rw [laurentCoefficient_neg,base j hj,Int.neg_zero]
  apply leadingCheck_sound (traceTerms s z p e d t) (leading s z) 16 x y nx ny cert
  rw [target]
  exact (basisFactor_bound.pow 7).mul (monoBound 2)

private theorem shiftRecover (s z : Int) (sign : s=1 ∨ s= -1) :
    (if s=1 then z else 1-z)=s*shift s z := by
  rcases sign with hs | hs <;> simp [shift,hs] <;> omega

private theorem exactExponents (s z p e : Int) (d t : Exponent) (x y : Int)
    (sign : s=1 ∨ s= -1) :
    ((firstExponent s p e d t)::remainingExponents s z p e d t).map (fun a => a.degree x y) =
      (fiveLongFifthRuns id false s z p (d.degree x y) (t.degree x y) e).map (fun row => 2*row.2) := by
  simp only [firstExponent,remainingExponents,initialExponent,List.map_cons,List.map_nil,
    degree_add,degree_fixed,degree_scale,fiveLongFifthRuns,fiveLongFifthInitial,id_eq,
    Bool.false_eq_true,ite_false,List.cons.injEq,and_true,Int.mul_one,shiftRecover s z sign]
  repeat' constructor <;> grind only

private theorem Candidate.excluded (q : Candidate) (central : q.central) (oriented : q.oriented) : False := by
  let s := q.sign
  let P := q.prefixSum
  let D := q.fourth
  let T := q.fourthSixthSum
  let E := q.fifth
  let Z := q.difference
  let A := E*D-(P+E)*T
  let C := P-A
  let F := T-D
  let G := 1+T-P-E+shift s Z
  let pos : Bool := decide (0 < D)
  have short := q.short_fifth
  have sign := q.short_sign
  have ⟨area,diff⟩ := squared_first_seven_run_moments q.word q.a q.b q.c q.d q.e q.f q.g
    q.ha q.hb q.hc q.hd q.he q.hf q.hg q.factor q.unit
  have core := squared_first_seven_run_second_core_zero q.word q.a q.b q.c q.d q.e q.f q.g
    q.ha q.hb q.hc q.hd q.he q.hf q.hg q.factor q.unit
  have ⟨diffCases,initial,secondZero,word⟩ := fiveLongFifth_normalized false s q.a.signedCopies q.b.signedCopies
    q.c.signedCopies q.d.signedCopies q.e.signedCopies q.f.signedCopies q.g.signedCopies
    q.rawDifference sign rfl diff area rfl core
  change Z=0 ∨ Z=1 at diffCases
  change fiveLongFifthCore id false P D T E Z=0 at secondZero
  change fiveLongFifthRuns id false s Z P D T E = _ at word
  have aValue : A=s*q.a.signedCopies := congrArg Prod.fst initial
  have cValue : C=s*q.c.signedCopies := by
    change P-A=s*q.c.signedCopies
    rw [aValue]
    change s*(q.a.signedCopies+q.c.signedCopies)-s*q.a.signedCopies=s*q.c.signedCopies
    rw [Int.mul_add]
    omega
  have fValue : F=s*q.f.signedCopies := by
    change s*(q.d.signedCopies+q.f.signedCopies)-s*q.d.signedCopies=s*q.f.signedCopies
    rw [Int.mul_add]
    omega
  have gValue : G=s*q.g.signedCopies := by
    have last := congrArg (fun ws : List (Bool × Int) => ws[6]!.2) word
    change (if s=1 then Z else 1-Z)+s*(1+T-(P+E))=q.g.signedCopies at last
    rw [shiftRecover s Z sign] at last
    have scale := congrArg (s*·) last
    rw [Int.mul_add,← Int.mul_assoc s s,← Int.mul_assoc s s,q.sign_square,Int.one_mul,Int.one_mul] at scale
    change 1+T-P-E+shift s Z=s*q.g.signedCopies
    omega
  have along : A ≤ -3 ∨ 3 ≤ A := by rw [aValue]; exact q.a.scaled_signedCopies_long s sign (q.bounds 0)
  have clong : C ≤ -3 ∨ 3 ≤ C := by rw [cValue]; exact q.c.scaled_signedCopies_long s sign (q.bounds 2)
  have dlong : D ≤ -3 ∨ 3 ≤ D := q.d.scaled_signedCopies_long s sign (q.bounds 3)
  have flong : F ≤ -3 ∨ 3 ≤ F := by rw [fValue]; exact q.f.scaled_signedCopies_long s sign (q.bounds 5)
  have glong : G ≤ -3 ∨ 3 ≤ G := by rw [gValue]; exact q.g.scaled_signedCopies_long s sign (q.bounds 6)
  have ⟨df,ad,ac⟩ := q.sign_profile
  have adSign : if E=1 then 0 < A*D else A*D < 0 := by
    rw [aValue]
    rcases short with hp | hn
    · rw [ite_eq_left hp]
      exact Int.pos_of_sign_eq_one (ad.trans hp)
    · rw [ite_eq_right (by omega : E ≠ 1)]
      exact Int.neg_of_sign_eq_neg_one (ad.trans hn)
  have edges := fiveLongSecondFifth_fourth_bounds P D T E short dlong flong (by change D*F<0; rwa [fValue])
    along clong adSign (by change A*C<0; rwa [aValue,cValue])
  have admissible : pos=true → E= -1 → P ≤ -2 → 1 ≤ T → P= -2 ∧ Z=1 ∧ 4 ≤ T := by
    intro positive he hp ht
    exact oriented he hp (of_decide_eq_true positive) ht
  have fourthBounds : if pos then
      3 ≤ D ∧ T+3 ≤ D ∧ E*(P+E)*T+3 ≤ D ∧ E*(P+E)*T+E*P+3 ≤ D
      else D ≤ -3 ∧ D ≤ T-3 ∧ D ≤ E*(P+E)*T-3 ∧ D ≤ E*(P+E)*T+E*P-3 := by
    rcases edges with positive | negative
    · have hp : pos=true := decide_eq_true (by omega : 0 < D)
      rwa [hp,ite_eq_left rfl]
    · have hp : pos=false := decide_eq_false (by omega : ¬ 0 < D)
      rwa [hp,ite_eq_right Bool.false_ne_true]
  have sumCases : T ≤ -2 ∨ 1 ≤ T := by have := q.sum_not_neg_one; have := q.nonzero_sum; omega
  have pmem := prefix_mem P E short central q.nonzero_prefix q.nonzero_prefix_through_fifth
  obtain ⟨axis,amem,edge,hit,x,y,nx,ny,dVal,tVal⟩ :=
    region_cover s Z P E D T pos sign diffCases short central pmem sumCases glong admissible fourthBounds
  let d := withSlack pos edge
  change d.degree x y=D at dVal
  have checked := region_checked s Z P E pos axis edge sign diffCases short pmem amem hit
  rcases Bool.or_eq_true_iff.mp checked with derivatives | laurent
  · have thirdZero := signedSquaredRunThirdScaled_of_unitJones q.word [q.a,q.b,q.c,q.d,q.e,q.f,q.g] q.factor q.unit
    have listed : [q.a,q.b,q.c,q.d,q.e,q.f,q.g].map (fun r => (r.second,r.signedCopies)) =
        fiveLongFifthRuns id false s Z P D T E := by
      rw [word]
      simp [q.ha,q.hb,q.hc,q.hd,q.he,q.hf,q.hg]
    rw [listed,signedSquaredRunThirdScaled_eq_transfer] at thirdZero
    exact derivatives_sound s Z P E d axis x y nx ny derivatives
      (by rw [dVal,tVal]; exact secondZero) (by rw [dVal,tVal]; exact thirdZero)
  · let double (r : KernelRun) : KernelRun := {r with copies := 2*r.copies}
    have alt : Alternating (double q.a) [double q.b,double q.c,double q.d,double q.e,double q.f,double q.g] :=
      .next (by simp [double,q.ha,q.hb]) (.next (by simp [double,q.hb,q.hc])
        (.next (by simp [double,q.hc,q.hd]) (.next (by simp [double,q.hd,q.he])
          (.next (by simp [double,q.he,q.hf]) (.next (by simp [double,q.hf,q.hg]) .last)))))
    have doubledExponent (r : KernelRun) : (double r).sign.exponent*((double r).copies:Int)=2*r.signedCopies := by
      simp only [double,Int.natCast_mul,KernelRun.signedCopies]
      grind only
    have exponentValues : ((firstExponent s P E d axis)::remainingExponents s Z P E d axis).map
        (fun a => a.degree x y) =
        [double q.a,double q.b,double q.c,double q.d,double q.e,double q.f,double q.g].map
          (fun r => r.sign.exponent*(r.copies:Int)) := by
      rw [exactExponents s Z P E d axis x y sign,dVal,tVal,word]
      simp only [List.map_cons,List.map_nil,doubledExponent]
    have exactTrace := affineKernelTrace_eq x y (firstExponent s P E d axis)
      (remainingExponents s Z P E d axis) (double q.a) _ alt exponentValues
    have target := wordMatrix_trace_target _ (squaredKernel_standardTrace_of_unitJones q.word
      (kernelRunLetters [q.a,q.b,q.c,q.d,q.e,q.f,q.g]) q.factor q.unit)
    change trace (wordMatrix (squaredRunsSeed [q.a,q.b,q.c,q.d,q.e,q.f,q.g])) = _ at target
    rw [squaredRunsSeed_eq_kernelRunsSeed] at target
    change trace (wordMatrix (kernelRunsSeed
      [double q.a,double q.b,double q.c,double q.d,double q.e,double q.f,double q.g])) = _ at target
    rw [show (double q.a).second=false from q.ha,target] at exactTrace
    exact laurentCheck_sound s Z P E d axis x y nx ny laurent exactTrace

/-- A seven-run alternating squared seed with five longer runs has
nonunit Jones polynomial after the normalized fifth power. -/
theorem _root_.Jones.TL₄.FoldKernelTransfer.normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true) (hg : g.second=false)
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length=5)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let q : Candidate := ⟨v,a,b,c,d,e,f,g,ha,hb,hc,hd,he,hf,hg,positive,count,factor,unit⟩
  obtain ⟨r,central,orientation⟩ := q.exists_oriented
  exact r.excluded central orientation


end Jones.TL₄.FoldKernelTransfer.SecondFifth

namespace Jones.TL₄.FoldKernelTransfer

/-- The five-longer-run exclusion holds in either generator order. -/
theorem normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_exactly_five_long
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (count : ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length=5)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have other {first second : Bool} (different : first ≠ second) : second = !first := by
    cases first <;> cases second <;> simp_all
  cases alt with
  | next ab alt =>
    cases alt with
    | next bc alt =>
      cases alt with
      | next cd alt =>
        cases alt with
        | next de alt =>
          cases alt with
          | next ef alt =>
            cases alt with
            | next fg _ =>
              have hb := other ab
              have hc : c.second=a.second := by rw [other bc,hb,Bool.not_not]
              have hd : d.second= !a.second := by rw [other cd,hc]
              have he : e.second=a.second := by rw [other de,hd,Bool.not_not]
              have hf : f.second= !a.second := by rw [other ef,he]
              have hg : g.second=a.second := by rw [other fg,hf,Bool.not_not]
              cases ha : a.second
              · exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong
                  v a b c d e f g ha (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd)
                  (he.trans ha) (by simpa [ha] using hf) (hg.trans ha) positive count factor unit
              · let final : KernelRun := ⟨false,a.sign.flip,a.copies⟩
                let body := [b,c,d,e,f,g]
                let seed := squaredRunsSeed (body++[final])
                have cycled := squared_second_seven_unitJones_cycle v a b c d e f g ha factor unit
                have cycledPositive : ∀ r ∈ body++[final], 0 < r.copies := by
                  intro r mem
                  rcases List.mem_append.mp mem with tail | last
                  · exact positive r (List.mem_cons_of_mem _ tail)
                  · have eq : r=final := by simpa using last
                    rw [eq]
                    exact positive a (by simp)
                have singleton : ([final].filter fun r => 2 < r.copies).length =
                    ([a].filter fun r => 2 < r.copies).length := by
                  by_cases long : 2<a.copies <;> simp [final,long]
                have cycledCount : ((body++[final]).filter fun r => 2 < r.copies).length=5 := by
                  change (([a]++body).filter fun r => 2 < r.copies).length=5 at count
                  simp only [List.filter_append,List.length_append] at count ⊢
                  omega
                exact normalized_fifthPower_not_unitJones_of_seven_squared_fiveLong
                  seed b c d e f g final (by simpa [ha] using hb) (hc.trans ha) (by simpa [ha] using hd)
                  (he.trans ha) (by simpa [ha] using hf) (hg.trans ha) rfl cycledPositive cycledCount rfl cycled

/-- A seven-run unit-Jones normalized fifth power has exactly four runs
of more than two squares. -/
theorem seven_alternating_squared_runs_longCount_eq_four_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    ([a,b,c,d,e,f,g].filter fun r => 2 < r.copies).length=4 := by
  rcases seven_alternating_squared_runs_longCount_of_unitJones v a b c d e f g alt positive factor unit
    with four | five
  · exact four
  · exact (normalized_fifthPower_not_unitJones_of_seven_alternating_squared_runs_exactly_five_long
      v a b c d e f g alt positive five factor unit).elim

private theorem squared_run_counts (runs : List KernelRun) (positive : ∀ r ∈ runs, 0 < r.copies) :
    (runs.filter fun r => r.copies == 1).length +
      (runs.filter fun r => r.copies == 2).length +
      (runs.filter fun r => 2 < r.copies).length = runs.length := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    have rest := ih fun u hu => positive u (List.mem_cons_of_mem _ hu)
    have rPos := positive r (by simp)
    by_cases one : r.copies=1
    · simp [one] at *
      omega
    by_cases two : r.copies=2
    · simp [two] at *
      omega
    have long : 2 < r.copies := by omega
    simp [one,two,long]
    omega

/-- Among the three short runs of a seven-run unit-Jones candidate,
there are either three single squares or two singles and one double. -/
theorem seven_alternating_squared_runs_shortCounts_of_unitJones
    (v : BraidWord 3) (a b c d e f g : KernelRun) (alt : Alternating a [b,c,d,e,f,g])
    (positive : ∀ r ∈ [a,b,c,d,e,f,g], 0 < r.copies)
    (factor : ArtinWord.ofWord v=ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩=oneCoefficient) :
    let singles := ([a,b,c,d,e,f,g].filter fun r => r.copies == 1).length
    let doubles := ([a,b,c,d,e,f,g].filter fun r => r.copies == 2).length
    (singles=3 ∧ doubles=0) ∨ (singles=2 ∧ doubles=1) := by
  have large := seven_alternating_squared_runs_longCount_eq_four_of_unitJones v a b c d e f g alt positive factor unit
  have small := seven_alternating_squared_runs_unitCount_of_unitJones v a b c d e f g alt positive factor unit
  have total := squared_run_counts [a,b,c,d,e,f,g] positive
  simp only [List.length_cons,List.length_nil] at total
  dsimp only
  omega

end Jones.TL₄.FoldKernelTransfer
