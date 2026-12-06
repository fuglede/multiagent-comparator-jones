import Proofs.FourStrandSquaredSixRunArithmetic
import Proofs.FourStrandSquaredFiveRuns

/-!
# A finite certificate for six forward squared runs

The test starts with exponents capped at two squares and refines only the
surviving patterns. At cap four it tests both ends of the cleared trace
and applies the arithmetic exclusions.
-/

namespace Jones.TL₄.FoldKernelTransfer

private abbrev Shape := Int × Int × Int × Int × Int × Int

private def shapeExponents (w : Shape) : List Int :=
  let (a,b,c,d,e,f) := w
  [a,b,c,d,e,f]

private def shapes (a b c d e f : List Int) : List Shape :=
  a.flatMap fun i => b.flatMap fun j => c.flatMap fun k => d.flatMap fun l => e.flatMap fun m =>
    f.map fun n => (i,j,k,l,m,n)

private def extensions (cap : Nat) (x : Int) : List Int :=
  if x = cap then [x,x+1] else if x = -(cap:Int) then [x,x-1] else [x]

private def expand (cap : Nat) (w : Shape) : List Shape :=
  let extensions := extensions cap
  let (a,b,c,d,e,f) := w
  shapes (extensions a) (extensions b) (extensions c) (extensions d) (extensions e) (extensions f)

private def run (side : Bool) (x : Int) : KernelRun :=
  ⟨side, if x < 0 then .negative else .positive,x.natAbs⟩

private def runs (w : Shape) : KernelRun × List KernelRun :=
  let (a,b,c,d,e,f) := w
  (run false a,[run true b, run false c, run true d, run false e,run true f])

private def possible (cap : Nat) (w : Shape) : Bool :=
  let (a,b,c,d,e,f) := w
  (shapeExponents w).any (fun n => n.natAbs = 1) && decide (ForwardSixCappedMomentTest cap a b c d e f)

private def upperZero (width : Nat) (w : Shape) : Bool :=
  let (first,rest) := runs w
  (squaredForwardRunBandCoefficients first rest width).toArray.all (· == 0)

private def lowerZero (width : Nat) (w : Shape) : Bool :=
  let (first,rest) := runs w
  (squaredForwardRunLowerCoefficients first rest width).toArray.all (· == 0)

private def adaptiveZero (w : Shape) : Bool :=
  let (first,rest) := runs w
  let upper := squaredForwardRunDegreeBound first rest-14
  let lower := squaredForwardRunReciprocalDegreeBound first rest+2
  let uc := (squaredForwardRunBandCoefficients first rest 6).toArray
  let lc := (squaredForwardRunLowerCoefficients first rest 6).toArray
  (List.range 6).all (fun k => (upper ≤ k || uc[k]! == 0) && (lower ≤ k || lc[k]! == 0))

private def excluded (w : Shape) : Bool :=
  let (a,b,c,d,e,f) := w
  haveI : Decidable (ForwardSixExcludedPattern a b c d e f) := by unfold ForwardSixExcludedPattern; infer_instance
  decide (ForwardSixExcludedPattern a b c d e f)

private def remaining (fst : Int) : List Shape := Id.run do
  let range := [-2,-1,1,2]
  let s2 := (shapes [fst] range range range range range).filter (fun w => possible 2 w && upperZero 2 w && lowerZero 2 w)
  let s3 := (s2.flatMap (expand 2)).filter (fun w => possible 3 w && upperZero 4 w && lowerZero 4 w)
  let s4 := (s3.flatMap (expand 3)).filter (fun w => possible 4 w && !excluded w && adaptiveZero w)
  return s4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem remaining_neg_two : remaining (-2) = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem remaining_neg_one : remaining (-1) = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem remaining_one : remaining 1 = [] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem remaining_two : remaining 2 = [] := by decide +kernel

private def cappedShape (cap : Nat) (a b c d e f : KernelRun) : Shape :=
  ((a.capCopies cap).signedCopies,(b.capCopies cap).signedCopies,(c.capCopies cap).signedCopies,
    (d.capCopies cap).signedCopies,(e.capCopies cap).signedCopies,(f.capCopies cap).signedCopies)

private theorem cap_positive (r : KernelRun) {cap : Nat} (hr : 0 < r.copies) (hc : 0 < cap) :
    0 < (r.capCopies cap).copies := by
  change 0 < min r.copies cap
  omega

private theorem run_signedCopies (r : KernelRun) (h : 0 < r.copies) : run r.second r.signedCopies = r := by
  obtain ⟨side,sign,n⟩ := r
  have pos : 0 < (n:Int) := by change 0 < n at h; omega
  have nonzero : n ≠ 0 := by change 0 < n at h; omega
  cases sign <;> simp [run,KernelRun.signedCopies,Sign.exponent,nonzero,Int.not_lt_of_ge (Int.le_of_lt pos)]

private theorem runs_cappedShape (cap : Nat) (hcap : 0 < cap) (a b c d e f : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true)
    (pos : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies) :
    runs (cappedShape cap a b c d e f) = (a.capCopies cap,[b,c,d,e,f].map fun r => r.capCopies cap) := by
  have eq (r : KernelRun) (side : Bool) (orient : r.second=side) (mem : r ∈ [a,b,c,d,e,f]) :
      run side (r.capCopies cap).signedCopies = r.capCopies cap := by
    subst side
    exact run_signedCopies _ (cap_positive r (pos r mem) hcap)
  simp only [runs,cappedShape,List.map_cons,List.map_nil]
  rw [eq a _ ha (by simp),eq b _ hb (by simp),eq c _ hc (by simp),
    eq d _ hd (by simp),eq e _ he (by simp),eq f _ hf (by simp)]

private theorem short_cappedShape (cap : Nat) (hcap : 0 < cap) (a b c d e f : KernelRun)
    (short : ∃ r ∈ [a,b,c,d,e,f], r.copies=1) :
    ((shapeExponents (cappedShape cap a b c d e f)).any fun n => n.natAbs = 1) = true := by
  obtain ⟨r,mem,one⟩ := short
  apply List.any_eq_true.mpr
  refine ⟨(r.capCopies cap).signedCopies,?_,?_⟩
  · change (r.capCopies cap).signedCopies ∈ [a,b,c,d,e,f].map (fun r => (r.capCopies cap).signedCopies)
    exact List.mem_map.mpr ⟨r,mem,rfl⟩
  · apply decide_eq_true
    obtain ⟨side,sign,copies⟩ := r
    change copies=1 at one
    subst copies
    have bound : 1 ≤ cap := by omega
    cases sign <;> simp [KernelRun.capCopies,KernelRun.signedCopies,Sign.exponent,Nat.min_eq_left bound]

private theorem cap_two_values (r : KernelRun) (hr : 0 < r.copies) :
    (r.capCopies 2).signedCopies ∈ ([-2,-1,1,2] : List Int) := by
  have nonzero := (r.capCopies 2).signedCopies_ne_zero (cap_positive r hr (by decide))
  rw [KernelRun.capCopies_signedCopies] at nonzero ⊢
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  unfold capSquaredExponent at *
  omega

private theorem extends_exponent (cap : Nat) (hcap : 0 < cap) (n : Int) :
    capSquaredExponent (cap+1) n ∈ extensions cap (capSquaredExponent cap n) := by
  dsimp only [extensions]
  unfold capSquaredExponent
  split
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  · split
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega

private theorem expands_cappedShape (cap : Nat) (hcap : 0 < cap) (a b c d e f : KernelRun) :
    cappedShape (cap+1) a b c d e f ∈ expand cap (cappedShape cap a b c d e f) := by
  simp only [cappedShape,expand,shapes,List.mem_flatMap,List.mem_map]
  refine ⟨_,?_,_,?_,_,?_,_,?_,_,?_,_,?_,rfl⟩ <;>
    rw [KernelRun.capCopies_signedCopies,KernelRun.capCopies_signedCopies] <;> exact extends_exponent cap hcap _

private theorem array_all_zero {width : Nat} (v : Vector Int width) (h : ∀ k (bound : k < width), v[k]=0) :
    (v.toArray.all fun x => x == 0) = true := by
  apply Array.all_eq_true.mpr
  intro k bound
  rw [Vector.getElem_toArray]
  exact beq_iff_eq.mpr (h k (by simpa using bound))

private theorem cap_four_preserves_excluded (a b c d e f : Int) :
    ForwardSixExcludedPattern (capSquaredExponent 4 a) (capSquaredExponent 4 b) (capSquaredExponent 4 c)
      (capSquaredExponent 4 d) (capSquaredExponent 4 e) (capSquaredExponent 4 f) ↔ ForwardSixExcludedPattern a b c d e f := by
  have one (n : Int) : capSquaredExponent 4 n=1 ↔ n=1 := by unfold capSquaredExponent; omega
  have negOne (n : Int) : capSquaredExponent 4 n = -1 ↔ n = -1 := by unfold capSquaredExponent; omega
  have zero (n : Int) : capSquaredExponent 4 n=0 ↔ n=0 := by unfold capSquaredExponent; omega
  have pos (n : Int) : 0<capSquaredExponent 4 n ↔ 0<n := by unfold capSquaredExponent; omega
  have neg (n : Int) : capSquaredExponent 4 n<0 ↔ n<0 := by unfold capSquaredExponent; omega
  have larger (n : Int) : 2<capSquaredExponent 4 n ↔ 2<n := by unfold capSquaredExponent; omega
  have prod : capSquaredExponent 4 d*capSquaredExponent 4 f<0 ↔ d*f<0 := by
    rw [← Int.sign_eq_neg_one_iff_neg (a := capSquaredExponent 4 d*capSquaredExponent 4 f),
      ← Int.sign_eq_neg_one_iff_neg (a := d*f)]
    simp [Int.sign_mul,capSquaredExponent_sign _ (by decide : 0 < 4)]
  have nonzero (n : Int) : capSquaredExponent 4 n ≠ 0 ↔ n ≠ 0 := not_congr (zero n)
  simp only [ForwardSixExcludedPattern,one,negOne,nonzero,pos,neg,larger,prod]

private theorem unitJones_mem_remaining
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true)
    (pos : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (firstPos : 0 < a.signedCopies+c.signedCopies+e.signedCopies)
    (secondPos : 0 < b.signedCopies+d.signedCopies+f.signedCopies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f]))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    cappedShape 4 a b c d e f ∈ remaining ((a.capCopies 2).signedCopies) := by
  let w := fun cap => cappedShape cap a b c d e f
  have runEq (cap : Nat) (hc' : 0 < cap) := runs_cappedShape cap hc' a b c d e f ha hb hc hd he hf pos
  have short := squared_forward_six_unitJones_one_short_run v a b c d e f ha hb hc hd he hf pos factor unit
  have possibleAt (cap : Nat) (hcap : 0 < cap) : possible cap (w cap) = true := by
    change ((shapeExponents (w cap)).any (fun n => n.natAbs=1) && _) = true
    refine Bool.and_eq_true_iff.mpr ⟨short_cappedShape cap hcap a b c d e f short,?_⟩
    exact decide_eq_true (squared_forward_six_unitJones_cappedMomentTest v a b c d e f ha hb hc hd he hf
      pos firstPos secondPos factor unit cap hcap)
  have upperAt (width : Nat) (small : width ≤ 5) : upperZero width (w ((width+3)/2)) = true := by
    unfold upperZero
    rw [runEq _ (by omega)]
    apply array_all_zero
    intro k inside
    have cap := squaredForwardRunBandCoefficients_cap a [b,c,d,e,f] width
    rw [cap,squaredForwardRunBandCoefficients_get _ _ _ _ inside]
    exact squared_forward_six_unitJones_band_coefficient_zero v a b c d e f ha hb hc hd he hf
      pos factor unit k (by omega)
  have lowerAt (width : Nat) (small : width ≤ 4) : lowerZero width (w ((width+3)/2)) = true := by
    unfold lowerZero
    rw [runEq _ (by omega)]
    apply array_all_zero
    intro k inside
    have cap := squaredForwardRunLowerCoefficients_cap a [b,c,d,e,f] width
    rw [cap]
    have alt : Alternating a [b,c,d,e,f] :=
      .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
        (.next (by simp [hd,he]) (.next (by simp [he,hf]) .last))))
    exact squared_forward_unitJones_lower_coefficient_zero v a [b,c,d,e,f] alt ha hf pos factor unit width k inside
      (by simpa [firstGeneratorRunCount,ha,hb,hc,hd,he,hf] using (show k+3 < 7 by omega))
  have allowed : excluded (w 4) = false := by
    letI : Decidable (ForwardSixExcludedPattern (a.capCopies 4).signedCopies (b.capCopies 4).signedCopies
        (c.capCopies 4).signedCopies (d.capCopies 4).signedCopies (e.capCopies 4).signedCopies (f.capCopies 4).signedCopies) := by
      unfold ForwardSixExcludedPattern
      infer_instance
    apply decide_eq_false
    simp only [KernelRun.capCopies_signedCopies,cap_four_preserves_excluded]
    intro shape
    exact normalized_fifthPower_not_unitJones_of_six_run_pattern v a b c d e f ha hb hc hd he hf
      firstPos secondPos factor shape unit
  have adaptive : adaptiveZero (w 4) = true := by
    unfold adaptiveZero
    rw [runEq _ (by decide)]
    apply List.all_eq_true.mpr
    intro k kMem
    have inside : k < 6 := List.mem_range.mp kMem
    let first := a.capCopies 4
    let rest := [b,c,d,e,f].map fun r => r.capCopies 4
    have alt : Alternating a [b,c,d,e,f] :=
      .next (by simp [ha,hb]) (.next (by simp [hb,hc]) (.next (by simp [hc,hd])
        (.next (by simp [hd,he]) (.next (by simp [he,hf]) .last))))
    obtain ⟨u,l⟩ := squared_forward_unitJones_capped_coefficients_zero v a [b,c,d,e,f] alt ha hf pos factor unit 6 k inside
    change (14 < squaredForwardRunDegreeBound first rest-(k:Int)) →
      (squaredForwardRunBandCoefficients first rest 6)[k]=0 at u
    change (-2 < squaredForwardRunReciprocalDegreeBound first rest-(k:Int)) →
      (squaredForwardRunLowerCoefficients first rest 6)[k]=0 at l
    change ((decide (squaredForwardRunDegreeBound first rest-14 ≤ (k:Int)) ||
      (squaredForwardRunBandCoefficients first rest 6).toArray[k]! == 0) &&
      (decide (squaredForwardRunReciprocalDegreeBound first rest+2 ≤ (k:Int)) ||
      (squaredForwardRunLowerCoefficients first rest 6).toArray[k]! == 0))=true
    apply Bool.and_eq_true_iff.mpr
    constructor
    · by_cases bound : squaredForwardRunDegreeBound first rest-14 ≤ (k:Int)
      · simp [bound]
      · have zero := u (by omega)
        rw [getElem!_pos _ _ (by simpa using inside),Vector.getElem_toArray,zero]
        simp
    · by_cases bound : squaredForwardRunReciprocalDegreeBound first rest+2 ≤ (k:Int)
      · simp [bound]
      · have zero := l (by omega)
        rw [getElem!_pos _ _ (by simpa using inside),Vector.getElem_toArray,zero]
        simp
  have base : w 2 ∈ shapes [(a.capCopies 2).signedCopies] [-2,-1,1,2] [-2,-1,1,2] [-2,-1,1,2] [-2,-1,1,2] [-2,-1,1,2] := by
    simp only [w,cappedShape,shapes,List.mem_flatMap,List.mem_map]
    refine ⟨_,by simp,_,?_,_,?_,_,?_,_,?_,_,?_,rfl⟩ <;> exact cap_two_values _ (pos _ (by simp))
  have upperTwo : upperZero 2 (w 2) = true := upperAt 2 (by decide)
  have upperFour : upperZero 4 (w 3) = true := upperAt 4 (by decide)
  have lowerTwo : lowerZero 2 (w 2) = true := lowerAt 2 (by decide)
  have lowerFour : lowerZero 4 (w 3) = true := lowerAt 4 (by decide)
  have stepTwo : w 3 ∈ expand 2 (w 2) := expands_cappedShape 2 (by decide) a b c d e f
  have stepThree : w 4 ∈ expand 3 (w 3) := expands_cappedShape 3 (by decide) a b c d e f
  unfold remaining
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨w 3,?_,stepThree⟩,?_⟩
  · refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨w 2,?_,stepTwo⟩,?_⟩
    · exact List.mem_filter.mpr ⟨base,by simp [possibleAt 2 (by decide),upperTwo,lowerTwo]⟩
    · simp [possibleAt 3 (by decide),upperFour,lowerFour]
  · change ((possible 4 (w 4) && !excluded (w 4)) && adaptiveZero (w 4))=true
    simp [possibleAt 4 (by decide),allowed,adaptive]

private theorem remaining_empty (start : Int) (mem : start ∈ ([-2,-1,1,2] : List Int)) : remaining start = [] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact remaining_neg_two
  · exact remaining_neg_one
  · exact remaining_one
  · exact remaining_two

private theorem forward_six_positive_totals_not_unitJones
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true)
    (pos : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (firstPos : 0 < a.signedCopies+c.signedCopies+e.signedCopies)
    (secondPos : 0 < b.signedCopies+d.signedCopies+f.signedCopies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  have candidate := unitJones_mem_remaining v a b c d e f ha hb hc hd he hf pos firstPos secondPos factor unit
  rw [remaining_empty _ (cap_two_values a (pos _ (by simp)))] at candidate
  exact List.not_mem_nil candidate

/-- Six forward alternating nonempty squared runs are incompatible with
unit Jones for the normalized fifth power. -/
theorem normalized_fifthPower_not_unitJones_of_squared_forward_six_runs
    (v : BraidWord 3) (a b c d e f : KernelRun)
    (ha : a.second=false) (hb : b.second=true) (hc : c.second=false)
    (hd : d.second=true) (he : e.second=false) (hf : f.second=true)
    (pos : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  rcases squared_forward_six_positive_totals_reduction v a b c d e f ha hb hc hd he hf pos factor unit with
    ⟨firstPos,secondPos,_⟩ | ⟨firstPos,secondPos,_,dualUnit⟩
  · exact forward_six_positive_totals_not_unitJones v a b c d e f ha hb hc hd he hf pos firstPos secondPos factor unit
  · have dualPos : ∀ r ∈ [f.dual,e.dual,d.dual,c.dual,b.dual,a.dual], 0 < r.copies := by
      intro r mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact pos f (by simp)
      · exact pos e (by simp)
      · exact pos d (by simp)
      · exact pos c (by simp)
      · exact pos b (by simp)
      · exact pos a (by simp)
    exact forward_six_positive_totals_not_unitJones _ _ _ _ _ _ _
      (by simp [KernelRun.dual,hf]) (by simp [KernelRun.dual,he]) (by simp [KernelRun.dual,hd])
      (by simp [KernelRun.dual,hc]) (by simp [KernelRun.dual,hb]) (by simp [KernelRun.dual,ha])
      dualPos firstPos secondPos rfl dualUnit

private theorem six_alternating_squared_runs_excluded
    (v : BraidWord 3) (a b c d e f : KernelRun) (alt : Alternating a [b,c,d,e,f])
    (positive : ∀ r ∈ [a,b,c,d,e,f], 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  cases alt with
  | next ab alt =>
    cases alt with
    | next bc alt =>
      cases alt with
      | next cd alt =>
        cases alt with
        | next de alt =>
          cases alt with
          | next ef _ =>
            cases ha : a.second <;> cases hb : b.second <;> cases hc : c.second <;>
              cases hd : d.second <;> cases he : e.second <;> cases hf : f.second <;>
              first
              | exact False.elim (ab (ha.trans hb.symm))
              | exact False.elim (bc (hb.trans hc.symm))
              | exact False.elim (cd (hc.trans hd.symm))
              | exact False.elim (de (hd.trans he.symm))
              | exact False.elim (ef (he.trans hf.symm))
              | exact normalized_fifthPower_not_unitJones_of_squared_forward_six_runs v a b c d e f
                  ha hb hc hd he hf positive factor
              | exact normalized_fifthPower_not_unitJones_of_squared_reverse_six_runs v a b c d e f
                  ha hb hc hd he hf (positive b (by simp)) (positive c (by simp)) (positive d (by simp)) factor

/-- The normalized fifth power detects the unknot for squared-generator
factors with one to six alternating nonempty runs. -/
theorem normalized_fifthPower_isUnknot_of_squared_at_most_six_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : (first::rest).length ≤ 6) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ := by
  by_cases small : (first::rest).length ≤ 5
  · exact normalized_fifthPower_isUnknot_of_squared_at_most_five_runs v first rest alt small positive factor unit
  have length : rest.length = 5 := by simp at count small; omega
  obtain _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, tail⟩⟩⟩⟩⟩ := rest
  all_goals simp at length
  subst tail
  exact False.elim (six_alternating_squared_runs_excluded v first b c d e f alt positive factor unit)

/-- The six-run detection theorem transfers to the negative reference. -/
theorem normalized_fifthPower_isUnknot_of_mirrored_squared_at_most_six_runs
    (v : BraidWord 3) (first : KernelRun) (rest : List KernelRun) (alt : Alternating first rest)
    (count : (first::rest).length ≤ 6) (positive : ∀ r ∈ first::rest, 0 < r.copies)
    (factor : ArtinWord.ofWord (v.map Crossing.mirror) = ArtinWord.ofWord (squaredRunsSeed (first::rest)))
    (unit : jonesCoefficient ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ = oneCoefficient) :
    IsUnknot ⟨3,addSignedFullTwists 2 (List.replicate 5 v).flatten⟩ := by
  apply normalized_fifthPower_isUnknot_of_mirror_seed v ?_ unit
  intro _ mirroredUnit
  exact normalized_fifthPower_isUnknot_of_squared_at_most_six_runs (v.map Crossing.mirror)
    first rest alt count positive factor mirroredUnit

end Jones.TL₄.FoldKernelTransfer
