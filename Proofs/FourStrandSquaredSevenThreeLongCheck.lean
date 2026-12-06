import Proofs.FourStrandSquaredSevenDerivativePolynomial

/-!
# Finite second-derivative checks for three longer squared runs

The checker first tries the derivative polynomial in the original
parameter. For a zero polynomial or a large root bound, it can use the
residue checks instead. The exponent residues are periodic with period
`16*d`, where `d` is the denominator of the parameterization. Only
integral residues passing both modular trace tests need a root check.
-/

namespace Jones.TL₄.FoldKernelTransfer

private abbrev Shape := Fin 7 → Int
private abbrev Numerators := Fin 7 → ExponentQuadratic

private def exponentShape (n : Numerators) (d t : Int) : Shape := fun h => (n h).eval t / d

private def threeLong (i j k : Fin 7) (w : Shape) : Bool :=
  2 < (w i).natAbs && 2 < (w j).natAbs && 2 < (w k).natAbs

private def acceptsResidue (i j : Fin 7) (n : Numerators) (d r : Int) : Bool :=
  (n i).eval r % d == 0 && (n j).eval r % d == 0 &&
    sevenSquaredTraceTests (fun h => exponentShape n d r h % 16)

private def passesAtRoot (i j k : Fin 7) (n : Numerators) (d r q : Int) : Bool :=
  let w := exponentShape n d (r + 16*d*q)
  threeLong i j k w && sevenSquaredNecessaryTests w

private def excludesResidue (i j k : Fin 7) (n : Numerators) (d r : Int) : Bool :=
  if acceptsResidue i j n d r then
    match (sevenSquaredDerivativePolynomial n d r).integerRoots with
    | none => false
    | some roots => roots.all fun q => !(passesAtRoot i j k n d r q)
  else true

private def canBeLong (p : ExponentQuadratic) (d : Int) : Bool :=
  p.quadratic != 0 || p.linear != 0 || 2 < (p.constant / d).natAbs

private theorem canBeLong_of_long (p : ExponentQuadratic) (d t : Int)
    (long : 2 < (p.eval t / d).natAbs) : canBeLong p d = true := by
  by_cases ha : p.quadratic = 0
  · by_cases hb : p.linear = 0
    · simpa [canBeLong,ha,hb,ExponentQuadratic.eval] using long
    · simp [canBeLong,hb]
  · simp [canBeLong,ha]

private def storedNumerators (n : Numerators) : Numerators :=
  let coefficients := Vector.ofFn n
  fun h => coefficients[h.val]

private theorem storedNumerators_eq (n : Numerators) : storedNumerators n = n := by
  funext h
  simp [storedNumerators]

private def acceptsResidue17 (i j : Fin 7) (n : Numerators) (d r : Int) : Bool :=
  (n i).eval r % d == 0 && (n j).eval r % d == 0 && sevenSquaredTraceTest17 (exponentShape n d r)

private def acceptsRoot (i j k : Fin 7) (n : Numerators) (d t : Int) : Bool :=
  let w := exponentShape n d t
  (n i).eval t % d == 0 && (n j).eval t % d == 0 && threeLong i j k w && sevenSquaredNecessaryTests w

private def curvePolynomial (constantBlocks : Bool) (n : Numerators) (d : Int) : HornerPolynomial :=
  if constantBlocks && decide (d = 1) then sevenSquaredIntegralDerivativePolynomial n
  else sevenSquaredCurveDerivativePolynomial n d

private theorem eval_curvePolynomial (constantBlocks : Bool) (n : Numerators) (d t : Int) :
    HornerPolynomial.eval t (curvePolynomial constantBlocks n d) =
      HornerPolynomial.eval t (sevenSquaredCurveDerivativePolynomial n d) := by
  cases constantBlocks <;> by_cases hd : d = 1 <;>
    simp [curvePolynomial, hd, eval_sevenSquaredIntegralDerivativePolynomial]

private def excludesByPolynomialRoots (i j k : Fin 7) (n : Numerators) (d : Int)
    (polynomial : HornerPolynomial) : Bool :=
  match polynomial.integerRootBound with
  | none => false
  | some bound =>
    if bound > 64 then false else
      match polynomial.integerRoots with
      | none => false
      | some roots => roots.all fun t => !(acceptsRoot i j k n d t)

private theorem excludesByPolynomialRoots_sound (i j k : Fin 7) (n : Numerators) (d t : Int)
    (polynomial : HornerPolynomial) (checked : excludesByPolynomialRoots i j k n d polynomial = true)
    (root : HornerPolynomial.eval t polynomial = 0) :
    acceptsRoot i j k n d t = false := by
  unfold excludesByPolynomialRoots at checked
  cases h : polynomial.integerRootBound with
  | none => simp [h] at checked
  | some B =>
    by_cases large : B > 64
    · simp [h,large] at checked
    · cases roots : polynomial.integerRoots with
      | none => simp [h,large,roots] at checked
      | some xs =>
        simp only [h,large,ite_false,roots] at checked
        have mem := (HornerPolynomial.mem_integerRoots roots).mpr root
        simpa using List.all_eq_true.mp checked t mem

private def excludesCurveByRoots (constantBlocks : Bool) (i j k : Fin 7) (n : Numerators) (d : Int) : Bool :=
  excludesByPolynomialRoots i j k n d (curvePolynomial constantBlocks n d)

private def excludesCurveByIntegralCore (i j k : Fin 7) (n : Numerators) (d z : Int) : Bool :=
  decide (d = 1) && excludesByPolynomialRoots i j k n d (sevenSquaredIntegralCorePolynomial n z)

private def pairIsConstant (f : ExponentCurve) : Bool :=
  f.first.quadratic == 0 && f.first.linear == 0 && f.second.quadratic == 0 && f.second.linear == 0

private def secondCore (w : Shape) (z : Int) : Int :=
  forwardSevenSecondCore id (w 0) (w 1) (w 2) (w 3) (w 0+w 2+w 4) (w 5) z

private def rejectsConstantPair (i j k : Fin 7) (n : Numerators) (z : Int) : Bool :=
  let w := fun h => (n h).constant
  !threeLong i j k w || (secondCore w z != 0 || !sevenSquaredNecessaryTests w)

private theorem constantPair_numerator (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve)
    (fixed : pairIsConstant f = true) (h : Fin 7) (t : Int) :
    (sevenSquaredThreeNumerator i j k p z f h).eval t = (sevenSquaredThreeNumerator i j k p z f h).constant := by
  have ⟨⟨⟨aq,al⟩,bq⟩,bl⟩ : ((f.first.quadratic = 0 ∧ f.first.linear = 0) ∧
      f.second.quadratic = 0) ∧ f.second.linear = 0 := by
    simpa only [pairIsConstant,Bool.and_eq_true,beq_iff_eq] using fixed
  have same := sevenSquaredThreeNumerator_eval_congr i j k p z f h (t := t) (u := 0)
    (by simp [ExponentQuadratic.eval,aq,al]) (by simp [ExponentQuadratic.eval,bq,bl])
  simpa [ExponentQuadratic.eval] using same

private def excludesCurveByResidues (i j k : Fin 7) (n : Numerators) (d : Int) : Bool :=
  (List.range (4*d).toNat).all fun u =>
    if acceptsResidue17 i j n d u then
      (List.range 4).all fun v => excludesResidue i j k n d (u + 4*d*v)
    else true

private def acceptsPackedResidue17 (i j : Fin 7) (n : Numerators) (d r : Int) : Bool :=
  let w := exponentShape n d r
  (n i).eval r % d == 0 && (n j).eval r % d == 0 &&
    modularForwardSevenTrace17Packed (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) == 13

private theorem acceptsPackedResidue17_eq (i j : Fin 7) (n : Numerators) (d r : Int) :
    acceptsPackedResidue17 i j n d r = acceptsResidue17 i j n d r := by
  unfold acceptsPackedResidue17
  dsimp only
  rw [modularForwardSevenTrace17Packed_eq]
  rfl

private def excludesCurveByTraceResidues (i j : Fin 7) (n : Numerators) (d : Int) : Bool :=
  (List.range (4*d).toNat).all fun u =>
    if acceptsPackedResidue17 i j n d u then
      (List.range 4).all fun v =>
        !(sevenSquaredTraceTest65537 (fun h => exponentShape n d (u + 4*d*v) h % 16))
    else true

private theorem excludesCurveByResidues_of_trace (i j k : Fin 7) (n : Numerators) (d : Int)
    (trace : excludesCurveByTraceResidues i j n d = true) : excludesCurveByResidues i j k n d = true := by
  apply List.all_eq_true.mpr
  intro u mem
  have item := List.all_eq_true.mp trace u mem
  rw [acceptsPackedResidue17_eq] at item
  by_cases passes : acceptsResidue17 i j n d u = true
  · simp only [passes, ite_true] at item ⊢
    apply List.all_eq_true.mpr
    intro v hv
    let r : Int := u + 4*d*v
    have no : sevenSquaredTraceTest65537 (fun h => exponentShape n d r h % 16) = false := by
      have rejected := List.all_eq_true.mp item v hv
      change !(sevenSquaredTraceTest65537 (fun h => exponentShape n d r h % 16)) = true at rejected
      cases hit : sevenSquaredTraceTest65537 (fun h => exponentShape n d r h % 16) <;> simp [hit] at rejected ⊢
    change excludesResidue i j k n d r = true
    simp [excludesResidue, acceptsResidue, sevenSquaredTraceTests, no]
  · simp [passes]

private def excludesCurve (constantBlocks : Bool) (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve) : Bool :=
  let n := storedNumerators (sevenSquaredThreeNumerator i j k p z f)
  let d := f.denominator
  if canBeLong (n i) d && canBeLong (n j) d && canBeLong (n k) d then
    excludesCurveByRoots constantBlocks i j k n d || excludesCurveByResidues i j k n d
  else true

private def checkTemplate (constantBlocks : Bool) (i j k : Fin 7) (p : Shape) : Bool :=
  ([0,1] : List Int).all fun z => (sevenSquaredThreeCurves i j k p z).all fun f =>
    excludesCurve constantBlocks i j k p z f

/-- Check both alternating differences for one short-exponent template. -/
def sevenThreeLongTemplate (i j k : Fin 7) (p : Shape) : Bool := checkTemplate false i j k p

/-- Check one template using the constant-block polynomial on integral curves. -/
def sevenThreeLongTemplateWithConstantBlocks (i j k : Fin 7) (p : Shape) : Bool := checkTemplate true i j k p

private def excludesCurveWithTracePrefilter (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve) : Bool :=
  let n := storedNumerators (sevenSquaredThreeNumerator i j k p z f)
  let d := f.denominator
  if canBeLong (n i) d && canBeLong (n j) d && canBeLong (n k) d then
    excludesCurveByTraceResidues i j n d || excludesCurveByRoots true i j k n d || excludesCurveByResidues i j k n d
  else true

private theorem excludesCurveWithTracePrefilter_eq (i j k : Fin 7) (p : Shape) (z : Int)
    (f : ExponentCurve) : excludesCurveWithTracePrefilter i j k p z f = excludesCurve true i j k p z f := by
  unfold excludesCurveWithTracePrefilter excludesCurve
  dsimp only
  split
  · cases trace : excludesCurveByTraceResidues i j
        (storedNumerators (sevenSquaredThreeNumerator i j k p z f)) f.denominator
    · simp
    · have h := excludesCurveByResidues_of_trace i j k _ _ trace
      simp [h]
  · rfl

private def excludesCurveWithCore (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve) : Bool :=
  let n := storedNumerators (sevenSquaredThreeNumerator i j k p z f)
  let d := f.denominator
  if canBeLong (n i) d && canBeLong (n j) d && canBeLong (n k) d then
    excludesCurveByTraceResidues i j n d || (excludesCurveByIntegralCore i j k n d z ||
      (excludesCurveByRoots true i j k n d || excludesCurveByResidues i j k n d))
  else true

private theorem excludesCurveWithCore_cases (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve)
    (checked : excludesCurveWithCore i j k p z f = true) :
    excludesCurve true i j k p z f = true ∨
      excludesCurveByIntegralCore i j k (sevenSquaredThreeNumerator i j k p z f) f.denominator z = true := by
  rw [← excludesCurveWithTracePrefilter_eq]
  unfold excludesCurveWithCore at checked
  unfold excludesCurveWithTracePrefilter
  dsimp only at checked ⊢
  split at checked
  · rename_i potential
    simp only [potential,ite_true]
    simp only [Bool.or_eq_true] at checked
    rcases checked with trace | integral | roots | residues
    · exact Or.inl (by simp [trace])
    · exact Or.inr (by simpa only [storedNumerators_eq] using integral)
    · exact Or.inl (by simp [roots])
    · exact Or.inl (by simp [residues])
  · rename_i notPotential
    exact Or.inl (by simp [notPotential])

private def excludesCurveCheckingPairs (checkPairs : Bool) (i j k : Fin 7) (p : Shape) (z : Int)
    (f : ExponentCurve) : Bool :=
  if checkPairs && pairIsConstant f then
    rejectsConstantPair i j k (storedNumerators (sevenSquaredThreeNumerator i j k p z f)) z
  else excludesCurveWithCore i j k p z f

private theorem excludesCurveCheckingPairs_cases (checkPairs : Bool) (i j k : Fin 7) (p : Shape)
    (z : Int) (f : ExponentCurve) (checked : excludesCurveCheckingPairs checkPairs i j k p z f = true) :
    excludesCurve true i j k p z f = true ∨
      excludesCurveByIntegralCore i j k (sevenSquaredThreeNumerator i j k p z f) f.denominator z = true ∨
      (pairIsConstant f = true ∧ rejectsConstantPair i j k (sevenSquaredThreeNumerator i j k p z f) z = true) := by
  unfold excludesCurveCheckingPairs at checked
  split at checked
  · rename_i fixed
    exact Or.inr (Or.inr ⟨(Bool.and_eq_true_iff.mp fixed).2,by simpa only [storedNumerators_eq] using checked⟩)
  · rcases excludesCurveWithCore_cases i j k p z f checked with original | quartic
    · exact Or.inl original
    · exact Or.inr (Or.inl quartic)

private def rejectsByBoundedCaps (i j k : Fin 7) (n : Numerators) (d bound : Int) : Bool :=
  let radius := bound.toNat
  (List.range (2*radius+1)).all fun offset => !acceptsRoot i j k n d ((offset : Int)-radius)

private def excludesByTightRoots (i j k : Fin 7) (n : Numerators) (d : Int)
    (p : HornerPolynomial) : Bool :=
  match ([6,12,24,48] : List Nat).find? p.leadingDominates with
  | none => false
  | some B =>
    (List.range (2*B-1)).all fun offset =>
      let t := (offset : Int) - (B-1)
      (t != 0 && p.lowestCoefficient % t != 0) || p.eval t != 0 || !acceptsRoot i j k n d t

private theorem excludesByTightRoots_sound (i j k : Fin 7) (n : Numerators) (d t : Int)
    (p : HornerPolynomial) (checked : excludesByTightRoots i j k n d p = true)
    (root : p.eval t = 0) : acceptsRoot i j k n d t = false := by
  unfold excludesByTightRoots at checked
  cases selected : ([6,12,24,48] : List Nat).find? p.leadingDominates with
  | none => simp [selected] at checked
  | some radius =>
    simp only [selected] at checked
    have inside := HornerPolynomial.natAbs_lt_of_leadingDominates (List.find?_some selected) root
    let offset := (t+(radius:Int)-1).toNat
    have offsetEq : (offset:Int) = t+radius-1 := Int.toNat_of_nonneg (by omega)
    have mem : offset ∈ List.range (2*radius-1) := List.mem_range.mpr (by omega)
    have reject := List.all_eq_true.mp checked offset mem
    have point : (offset:Int)-((radius:Int)-1) = t := by omega
    rw [point] at reject
    by_cases zero : t = 0
    · have rootAtZero : p.eval 0 = 0 := zero ▸ root
      simpa [zero,rootAtZero] using reject
    · have divides := Int.emod_eq_zero_of_dvd (HornerPolynomial.dvd_lowestCoefficient zero root)
      simpa [root,divides] using reject

private def CoreCurveExclusion (i j k : Fin 7) (n : Numerators) (d z : Int) : Prop :=
  ∀ t, (sevenSquaredIntegralCorePolynomial n z).eval t = 0 → acceptsRoot i j k n d t = false

private theorem coreCurveExclusion_of_integral (i j k : Fin 7) (n : Numerators) (d z : Int)
    (checked : excludesCurveByIntegralCore i j k n d z = true) : CoreCurveExclusion i j k n d z := by
  intro t root
  exact excludesByPolynomialRoots_sound i j k n d t _ (Bool.and_eq_true_iff.mp checked).2 root

private def CurveCheckEvidence (constantBlocks : Bool) (i j k : Fin 7) (p : Shape) (z : Int)
    (f : ExponentCurve) : Prop :=
  let n := sevenSquaredThreeNumerator i j k p z f
  excludesCurve constantBlocks i j k p z f = true ∨
    CoreCurveExclusion i j k n f.denominator z ∨
    (pairIsConstant f = true ∧ rejectsConstantPair i j k n z = true) ∨
    rejectsByBoundedCaps i j k n f.denominator (sevenSquaredThreeParameterBound i j k p z f) = true

private def excludesCurveWithBoundedCaps (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve) : Bool :=
  let n := storedNumerators (sevenSquaredThreeNumerator i j k p z f)
  let d := f.denominator
  if canBeLong (n i) d && canBeLong (n j) d && canBeLong (n k) d then
    excludesCurveByIntegralCore i j k n d z || (excludesCurveByTraceResidues i j n d ||
      (if (sevenSquaredIntegralCorePolynomial n z).integerRootBound.isNone then
        rejectsByBoundedCaps i j k n d (sevenSquaredThreeParameterBound i j k p z f)
      else excludesCurveByRoots true i j k n d || excludesCurveByResidues i j k n d))
  else true

private theorem excludesCurveWithBoundedCaps_cases (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve)
    (checked : excludesCurveWithBoundedCaps i j k p z f = true) : CurveCheckEvidence true i j k p z f := by
  unfold CurveCheckEvidence
  rw [← excludesCurveWithTracePrefilter_eq]
  unfold excludesCurveWithBoundedCaps at checked
  unfold excludesCurveWithTracePrefilter
  dsimp only at checked ⊢
  split at checked
  · rename_i potential
    simp only [potential,ite_true]
    simp only [Bool.or_eq_true] at checked
    rcases checked with integral | trace | fallback
    · exact Or.inr (Or.inl (coreCurveExclusion_of_integral i j k _ _ _ (by simpa only [storedNumerators_eq] using integral)))
    · exact Or.inl (by simp [trace])
    · split at fallback
      · exact Or.inr (Or.inr (Or.inr (by simpa only [storedNumerators_eq] using fallback)))
      · rcases Bool.or_eq_true_iff.mp fallback with roots | residues
        · exact Or.inl (by simp [roots])
        · exact Or.inl (by simp [residues])
  · rename_i notPotential
    exact Or.inl (by simp [notPotential])

private inductive CurveCheck where
  | derivative | constantPairs | boundedCaps | tightRoots

private def checkCurve (method : CurveCheck) (i j k : Fin 7) (p : Shape) (z : Int) (f : ExponentCurve) : Bool :=
  match method with
  | .derivative => excludesCurveCheckingPairs false i j k p z f
  | .constantPairs => excludesCurveCheckingPairs true i j k p z f
  | .boundedCaps => if pairIsConstant f then excludesCurveCheckingPairs true i j k p z f
                    else excludesCurveWithBoundedCaps i j k p z f

  | .tightRoots =>
    let n := storedNumerators (sevenSquaredThreeNumerator i j k p z f)
    let d := f.denominator
    if pairIsConstant f then excludesCurveCheckingPairs true i j k p z f
    else if canBeLong (n i) d && canBeLong (n j) d && canBeLong (n k) d then
      excludesByTightRoots i j k n d (sevenSquaredIntegralCorePolynomial n z) ||
        excludesCurveWithBoundedCaps i j k p z f
    else excludesCurveWithBoundedCaps i j k p z f

private theorem checkCurve_cases (method : CurveCheck) (i j k : Fin 7) (p : Shape) (z : Int)
    (f : ExponentCurve) (checked : checkCurve method i j k p z f = true) : CurveCheckEvidence true i j k p z f := by
  have old {pairs : Bool} (success : excludesCurveCheckingPairs pairs i j k p z f = true) :
      CurveCheckEvidence true i j k p z f := by
    rcases excludesCurveCheckingPairs_cases pairs i j k p z f success with original | quartic | fixed
    · exact Or.inl original
    · exact Or.inr (Or.inl (coreCurveExclusion_of_integral i j k _ _ _ quartic))
    · exact Or.inr (Or.inr (Or.inl fixed))
  cases method with
  | derivative => exact old checked
  | constantPairs => exact old checked
  | boundedCaps =>
    change (if pairIsConstant f then excludesCurveCheckingPairs true i j k p z f
      else excludesCurveWithBoundedCaps i j k p z f) = true at checked
    split at checked
    · exact old checked
    · exact excludesCurveWithBoundedCaps_cases i j k p z f checked

  | tightRoots =>
    unfold checkCurve at checked
    dsimp only at checked
    split at checked
    · exact old checked
    · split at checked
      · rcases Bool.or_eq_true_iff.mp checked with tight | bounded
        · apply Or.inr ∘ Or.inl
          intro t root
          have passed := excludesByTightRoots_sound i j k
            (storedNumerators (sevenSquaredThreeNumerator i j k p z f)) f.denominator t
            _ tight (by simpa only [storedNumerators_eq] using root)
          simpa only [storedNumerators_eq] using passed
        · exact excludesCurveWithBoundedCaps_cases i j k p z f bounded
      · exact excludesCurveWithBoundedCaps_cases i j k p z f checked

/-- Check each area curve's modular trace residues before constructing
its derivative polynomial. -/
def sevenThreeLongTemplateWithTracePrefilter (i j k : Fin 7) (p : Shape) : Bool :=
  ([0,1] : List Int).all fun z =>
    (sevenSquaredThreeCurves i j k p z).all fun f => excludesCurveWithTracePrefilter i j k p z f

/-- The trace prefilter preserves the constant-block certificate. -/
theorem sevenThreeLongTemplateWithTracePrefilter_eq (i j k : Fin 7) (p : Shape) :
    sevenThreeLongTemplateWithTracePrefilter i j k p = sevenThreeLongTemplateWithConstantBlocks i j k p := by
  unfold sevenThreeLongTemplateWithTracePrefilter sevenThreeLongTemplateWithConstantBlocks checkTemplate
  apply List.all_congr rfl
  intro z
  apply List.all_congr rfl
  exact excludesCurveWithTracePrefilter_eq i j k p z

/-- The finite second-derivative check for the specified three positions. -/
def sevenThreeLongSlice (i j k : Fin 7) : Bool :=
  (sevenSquaredExponentTemplates (sevenSquaredThreeChoices i j k)).all (sevenThreeLongTemplate i j k)

/-- The complete slice using the constant-block checker. -/
def sevenThreeLongSliceWithConstantBlocks (i j k : Fin 7) : Bool :=
  (sevenSquaredExponentTemplates (sevenSquaredThreeChoices i j k)).all
    (sevenThreeLongTemplateWithConstantBlocks i j k)

/-- The part of a three-long-run slice with a prescribed short exponent. -/
def sevenThreeLongSliceBatch (i j k h : Fin 7) (e : Int) : Bool :=
  (sevenSquaredExponentTemplates fun a => if a = h then [e] else sevenSquaredThreeChoices i j k a).all
    (sevenThreeLongTemplate i j k)

private theorem all_templates_of_batches (choices : Fin 7 → List Int)
    (check : Shape → Bool) (h : Fin 7)
    (batches : ∀ e ∈ choices h,
      (sevenSquaredExponentTemplates fun a => if a = h then [e] else choices a).all check = true) :
    (sevenSquaredExponentTemplates choices).all check = true := by
  apply List.all_eq_true.mpr
  intro p mem
  have choice (a : Fin 7) := sevenSquaredExponentTemplates_mem mem a
  have batchMem : p ∈ sevenSquaredExponentTemplates (fun a => if a = h then [p h] else choices a) := by
    apply mem_sevenSquaredExponentTemplates
    intro a
    by_cases eq : a = h
    · simp [eq]
    · simpa [eq] using choice a
  exact List.all_eq_true.mp (batches (p h) (choice h)) p batchMem

private theorem all_templates_of_short_exponent_batches (choices : Fin 7 → List Int)
    (check : Shape → Bool) (h : Fin 7) (shortChoices : choices h = [-2,-1,1,2])
    (batches : ∀ e ∈ ([-2,-1,1,2] : List Int),
      (sevenSquaredExponentTemplates fun a => if a = h then [e] else choices a).all check = true) :
    (sevenSquaredExponentTemplates choices).all check = true :=
  all_templates_of_batches choices check h (by simpa only [shortChoices] using batches)

/-- The short-exponent batches cover the whole slice. -/
theorem sevenThreeLongSlice_of_batches (i j k h : Fin 7) (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ e ∈ ([-2,-1,1,2] : List Int), sevenThreeLongSliceBatch i j k h e = true) :
    sevenThreeLongSlice i j k = true := by
  exact all_templates_of_short_exponent_batches _ _ h (by simp [sevenSquaredThreeChoices,hi,hj,hk]) batches

/-- A batch with two prescribed short exponents. -/
def sevenThreeLongSliceSubbatch (i j k h l : Fin 7) (e f : Int) : Bool :=
  (sevenSquaredExponentTemplates fun a => if a = l then [f] else
    if a = h then [e] else sevenSquaredThreeChoices i j k a).all (sevenThreeLongTemplate i j k)

/-- The four choices for a second short position cover the original batch. -/
theorem sevenThreeLongSliceBatch_of_subbatches (i j k h l : Fin 7) (e : Int)
    (lh : l ≠ h) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k)
    (batches : ∀ f ∈ ([-2,-1,1,2] : List Int), sevenThreeLongSliceSubbatch i j k h l e f = true) :
    sevenThreeLongSliceBatch i j k h e = true := by
  exact all_templates_of_short_exponent_batches _ _ l
    (by simp [sevenSquaredThreeChoices,lh,li,lj,lk]) batches

/-- The subbatch verifier using the constant-block polynomial. -/
def sevenThreeLongSliceSubbatchWithConstantBlocks (i j k h l : Fin 7) (e f : Int) : Bool :=
  (sevenSquaredExponentTemplates fun a => if a = l then [f] else
    if a = h then [e] else sevenSquaredThreeChoices i j k a).all (sevenThreeLongTemplateWithConstantBlocks i j k)

/-- Test a subbatch by ruling out absent modular trace residues first. -/
def sevenThreeLongSliceSubbatchWithTracePrefilter (i j k h l : Fin 7) (e f : Int) : Bool :=
  (sevenSquaredExponentTemplates fun a => if a = l then [f] else
    if a = h then [e] else sevenSquaredThreeChoices i j k a).all (sevenThreeLongTemplateWithTracePrefilter i j k)

/-- The prefiltered subbatch can be used in the existing certificate. -/
theorem sevenThreeLongSliceSubbatchWithTracePrefilter_eq (i j k h l : Fin 7) (e f : Int) :
    sevenThreeLongSliceSubbatchWithTracePrefilter i j k h l e f =
      sevenThreeLongSliceSubbatchWithConstantBlocks i j k h l e f := by
  apply List.all_congr rfl
  exact sevenThreeLongTemplateWithTracePrefilter_eq i j k

/-- The constant-block batch with one prescribed short exponent. -/
def sevenThreeLongSliceBatchWithConstantBlocks (i j k h : Fin 7) (e : Int) : Bool :=
  (sevenSquaredExponentTemplates fun a => if a = h then [e] else sevenSquaredThreeChoices i j k a).all
    (sevenThreeLongTemplateWithConstantBlocks i j k)

/-- The four choices at a short position cover a constant-block slice. -/
theorem sevenThreeLongSliceWithConstantBlocks_of_batches
    (i j k h : Fin 7) (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ e ∈ ([-2,-1,1,2] : List Int), sevenThreeLongSliceBatchWithConstantBlocks i j k h e = true) :
    sevenThreeLongSliceWithConstantBlocks i j k = true := by
  exact all_templates_of_short_exponent_batches _ _ h (by simp [sevenSquaredThreeChoices,hi,hj,hk]) batches

/-- The four choices for a second short position cover a constant-block batch. -/
theorem sevenThreeLongSliceBatchWithConstantBlocks_of_subbatches
    (i j k h l : Fin 7) (e : Int) (lh : l ≠ h) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k)
    (batches : ∀ f ∈ ([-2,-1,1,2] : List Int), sevenThreeLongSliceSubbatchWithConstantBlocks i j k h l e f = true) :
    sevenThreeLongSliceBatchWithConstantBlocks i j k h e = true := by
  exact all_templates_of_short_exponent_batches _ _ l
    (by simp [sevenSquaredThreeChoices,lh,li,lj,lk]) batches

private theorem short_template_value (i j k : Fin 7) (w : Shape) (h : Fin 7)
    (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k) : sevenSquaredThreeTemplate i j k w h = w h := by
  change (if h = k then 0 else if h = j then 0 else if h = i then 0 else w h) = _
  simp [hi,hj,hk]

private theorem template_mem_batch (i j k h : Fin 7) (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (e : Int) (w : Shape) (nonzero : ∀ a, w a ≠ 0)
    (short : ∀ a, a ≠ i → a ≠ j → a ≠ k → (w a).natAbs ≤ 2) (atH : w h = e) :
    sevenSquaredThreeTemplate i j k w ∈
      sevenSquaredExponentTemplates (fun a => if a = h then [e] else sevenSquaredThreeChoices i j k a) := by
  have mem := sevenSquaredThreeTemplate_mem i j k w nonzero short
  apply mem_sevenSquaredExponentTemplates
  intro a
  by_cases eq : a = h
  · simp [eq, short_template_value i j k w h hi hj hk, atH]
  · simpa [eq] using sevenSquaredExponentTemplates_mem mem a

/-- A checked constant-block subbatch certifies each of its templates. -/
theorem sevenThreeLongTemplateWithConstantBlocks_of_subbatch
    (i j k h l : Fin 7) (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) (e f : Int)
    (w : Fin 7 → Int) (nonzero : ∀ a, w a ≠ 0)
    (short : ∀ a, a ≠ i → a ≠ j → a ≠ k → (w a).natAbs ≤ 2)
    (atH : w h = e) (atL : w l = f)
    (checked : sevenThreeLongSliceSubbatchWithConstantBlocks i j k h l e f = true) :
    sevenThreeLongTemplateWithConstantBlocks i j k (sevenSquaredThreeTemplate i j k w) = true := by
  let p := sevenSquaredThreeTemplate i j k w
  have p_mem := sevenSquaredThreeTemplate_mem i j k w nonzero short
  have fixed := short_template_value i j k w
  have subbatchMem : p ∈ sevenSquaredExponentTemplates
      (fun a => if a = l then [f] else if a = h then [e] else sevenSquaredThreeChoices i j k a) := by
    apply mem_sevenSquaredExponentTemplates
    intro a
    by_cases al : a = l
    · simp [al, p, fixed l li lj lk, atL]
    · by_cases ah : a = h
      · have sep : h ≠ l := by simpa [ah] using al
        simp [ah, sep, p, fixed h hi hj hk, atH]
      · simpa [al, ah] using sevenSquaredExponentTemplates_mem p_mem a
  exact List.all_eq_true.mp checked p subbatchMem

private theorem exponentShape_shift (n : Numerators) (m d r q : Int) (hd : d ≠ 0) :
    ∀ h, (n h).eval (r + m*d*q) % d = (n h).eval r % d ∧
      exponentShape n d (r + m*d*q) h % m = exponentShape n d r h % m := by
  intro h
  let p := n h
  let delta := (m*d*p.quadratic*q + (2*p.quadratic*r+p.linear))*q
  have expansion : p.eval (r + m*d*q) = p.eval r + (m*delta)*d := by
    dsimp [p,delta,ExponentQuadratic.eval]
    grind only
  change p.eval (r + m*d*q) % d = p.eval r % d ∧
    (p.eval (r + m*d*q) / d) % m = (p.eval r / d) % m
  rw [expansion, Int.add_mul_ediv_right _ _ hd]
  simp

private theorem excludesResidue_sound (i j k : Fin 7) (n : Numerators) (d r q : Int)
    (checked : excludesResidue i j k n d r = true)
    (passes : acceptsResidue i j n d r = true)
    (root : HornerPolynomial.eval q (sevenSquaredDerivativePolynomial n d r) = 0) :
    passesAtRoot i j k n d r q = false := by
  simp only [excludesResidue, passes, ite_true] at checked
  cases h : (sevenSquaredDerivativePolynomial n d r).integerRoots with
  | none => simp [h] at checked
  | some roots =>
    rw [h] at checked
    have mem := (HornerPolynomial.mem_integerRoots h).mpr root
    have excluded := List.all_eq_true.mp checked q mem
    simpa using excluded

private theorem unitJones_impossible_of_checkTemplate (constantBlocks : Bool)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : let w := sevenSquaredSignedExponents a b c d e f g
      let p := sevenSquaredThreeTemplate i j k w
      ∀ z ∈ ([0,1] : List Int), z = w 0-w 1+w 2-w 3+w 4-w 5+w 6 →
        jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ = oneCoefficient →
        ∀ f ∈ sevenSquaredThreeCurves i j k p z, CurveCheckEvidence constantBlocks i j k p z f)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  let z := w 0-w 1+w 2-w 3+w 4-w 5+w 6
  obtain ⟨zMem,curve,curveMem,r,q,posD,rLower,rUpper,rPassing,exponents,rootAtRepresentative⟩ :=
    sevenSquaredDerivativePolynomial_root_of_unitJones_at_difference v a b c d e f g ha hb hc hd he hf hg
      positive i j k ij jk factor unit
  let d₀ := curve.denominator
  let n := sevenSquaredThreeNumerator i j k p z curve
  let t := r + 16*d₀*q
  let r₀ := t % (16*d₀)
  let q₀ := t / (16*d₀)
  have td : t = r₀ + 16*d₀*q₀ := by
    have parts := (Int.emod_add_ediv_mul t (16*d₀)).symm
    rwa [Int.mul_comm (t / (16*d₀)) (16*d₀)] at parts
  have dn : d₀ ≠ 0 := by omega
  have wd : exponentShape n d₀ t = w := funext fun h => (exponents h).2.2
  have passing := sevenSquaredNecessaryTests_of_unitJones v a b c d e f g w rfl ha hb hc hd he hf hg positive factor unit
  have residues (h : Fin 7) : w h % 16 = exponentShape n d₀ r₀ h % 16 := by
    have matched := (exponentShape_shift n 16 d₀ r₀ q₀ dn h).2
    rwa [← td, wd] at matched
  have ints (h : Fin 7) : (n h).eval r₀ % d₀ = 0 := by
    have original := (exponentShape_shift n 16 d₀ r q dn h).1
    have canonical := (exponentShape_shift n 16 d₀ r₀ q₀ dn h).1
    change (n h).eval t % d₀ = (n h).eval r % d₀ at original
    rw [← td,original] at canonical
    exact canonical.symm.trans (exponents h).1
  have accepted : acceptsResidue i j n d₀ r₀ = true := by
    have tracePasses := sevenSquaredTraceTests_of_necessary passing
    rw [sevenSquaredTraceTests_congr (r := fun h => exponentShape n d₀ r₀ h % 16)
      (by intro h; simpa using residues h)] at tracePasses
    simp [acceptsResidue,ints,tracePasses]
  have potential (h : Fin 7) (longRun : 2 < (w h).natAbs) : canBeLong (n h) d₀ = true := by
    rw [← wd] at longRun
    exact canBeLong_of_long (n h) d₀ t longRun
  have full : threeLong i j k w = true := by
    rcases long with ⟨li,lj,lk⟩
    simp only [threeLong,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨li,lj⟩,lk⟩
  have dOne : d₀ = 1 := sevenSquaredThreeCurves_denominator i j k p z curve curveMem
  have core : secondCore w z = 0 := by
    have zEq : z = w 0+w 2+w 4+w 6-(w 1+w 3+w 5) := by dsimp [z]; omega
    unfold secondCore
    rw [zEq]
    exact squared_first_seven_run_second_core_zero v a b c d e f g ha hb hc hd he hf hg factor unit
  have evidence := verified z zMem rfl unit curve curveMem
  dsimp only [CurveCheckEvidence] at evidence
  rcases evidence.symm with (integralCore | ⟨fixed,rejected⟩ | bounded) | slice
  · have values (h : Fin 7) : (n h).eval t = w h := by
      have value : (n h).eval t / d₀ = w h := (exponents h).2.2
      simpa only [dOne,Int.ediv_one] using value
    have coreRoot : HornerPolynomial.eval t (sevenSquaredIntegralCorePolynomial n z) = 0 := by
      rw [eval_sevenSquaredIntegralCorePolynomial]
      simp only [values]
      exact core
    have reject := integralCore t coreRoot
    change acceptsRoot i j k n d₀ t = false at reject
    unfold acceptsRoot at reject
    dsimp only at reject
    rw [wd] at reject
    simp [dOne,full,passing] at reject
  · have values : (fun h => (n h).constant) = w := by
      funext h
      have matchValue : (n h).eval t / d₀ = w h := (exponents h).2.2
      rw [dOne,Int.ediv_one,constantPair_numerator i j k p z curve fixed h t] at matchValue
      exact matchValue
    change rejectsConstantPair i j k n z = true at rejected
    simp [rejectsConstantPair,values,full,core,passing] at rejected
  · let B := sevenSquaredThreeParameterBound i j k p z curve
    change -B ≤ r at rLower
    change r ≤ B at rUpper
    let radius := B.toNat
    let offset := (r+(radius:Int)).toNat
    have castRadius : (radius:Int) = B := Int.toNat_of_nonneg (by omega)
    have castOffset : (offset:Int) = r+radius := Int.toNat_of_nonneg (by omega)
    have mem : offset ∈ List.range (2*radius+1) := List.mem_range.mpr (by omega)
    have tEq : (offset:Int)-radius = r := by omega
    have reject : (!acceptsRoot i j k n d₀ r) = true := by
      have item := List.all_eq_true.mp bounded offset mem
      rw [tEq] at item
      exact item
    have capLong (h : Fin 7) : 2 < (w h).natAbs ↔ 2 < (exponentShape n d₀ r h).natAbs := by
      have equal : capSquaredExponent 3 (w h) = capSquaredExponent 3 (exponentShape n d₀ r h) := (exponents h).2.1
      rw [longSquaredExponent_iff_cap (w h),longSquaredExponent_iff_cap (exponentShape n d₀ r h),equal]
    have repLong : threeLong i j k (exponentShape n d₀ r) = true := by
      simp only [threeLong,Bool.and_eq_true,decide_eq_true_eq] at full ⊢
      exact ⟨⟨(capLong i).mp full.1.1,(capLong j).mp full.1.2⟩,(capLong k).mp full.2⟩
    have accept : acceptsRoot i j k n d₀ r = true := by
      have ni : (n i).eval r % d₀ = 0 := (exponents i).1
      have nj : (n j).eval r % d₀ = 0 := (exponents j).1
      change sevenSquaredNecessaryTests (exponentShape n d₀ r) = true at rPassing
      simp [acceptsRoot,ni,nj,repLong,rPassing]
    simp [accept] at reject
  have coverage : excludesCurveByRoots constantBlocks i j k n d₀ = true ∨ excludesCurveByResidues i j k n d₀ = true := by
    rcases long with ⟨li,lj,lk⟩
    unfold excludesCurve at slice
    simp only [storedNumerators_eq] at slice
    change (if canBeLong (n i) d₀ && canBeLong (n j) d₀ && canBeLong (n k) d₀ then _ else true) = true at slice
    simpa only [potential i li,potential j lj,potential k lk,Bool.true_and,ite_true,Bool.or_eq_true] using slice
  rcases coverage with direct | residuesChecked
  · have integral (h : Fin 7) : (n h).eval t % d₀ = 0 :=
      (exponentShape_shift n 16 d₀ r q dn h).1.trans (exponents h).1
    have root := sevenSquaredCurveDerivativePolynomial_root_of_residue n d₀ r q dn integral rootAtRepresentative
    rw [← eval_curvePolynomial constantBlocks] at root
    have reject := excludesByPolynomialRoots_sound i j k n d₀ t _ direct root
    simp [acceptsRoot,integral,wd,full,passing] at reject
  unfold excludesCurveByResidues at residuesChecked
  let u := r₀ % (4*d₀)
  let v₀ := r₀ / (4*d₀)
  have du : 0 < 4*d₀ := by omega
  have ulo : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have uhi : u < 4*d₀ := Int.emod_lt_of_pos _ du
  have rlo : 0 ≤ r₀ := Int.emod_nonneg _ (by omega)
  have rhi : r₀ < 16*d₀ := Int.emod_lt_of_pos _ (by omega)
  have vlo : 0 ≤ v₀ := Int.ediv_nonneg rlo (by omega)
  have vhi : v₀ < 4 := Int.ediv_lt_of_lt_mul du (by omega)
  have ur : r₀ = u + 4*d₀*v₀ := by
    have parts := (Int.emod_add_ediv_mul r₀ (4*d₀)).symm
    rwa [Int.mul_comm (r₀ / (4*d₀)) (4*d₀)] at parts
  have accepted17 : acceptsResidue17 i j n d₀ u = true := by
    have traces := sevenSquaredTraceTests_of_necessary passing
    have small : sevenSquaredTraceTest17 w = true := (Bool.and_eq_true_iff.mp traces).1
    have residue4 (h : Fin 7) : w h%4 = exponentShape n d₀ u h%4 := by
      have period := (exponentShape_shift n 4 d₀ u v₀ dn h).2
      rw [← ur] at period
      have h16 := residues h
      omega
    have integral (h : Fin 7) : (n h).eval u % d₀ = 0 := by
      have period := (exponentShape_shift n 4 d₀ u v₀ dn h).1
      rw [← ur,ints h] at period
      exact period.symm
    rw [sevenSquaredTraceTest17_congr residue4] at small
    simp [acceptsResidue17,integral,small]
  have checked : excludesResidue i j k n d₀ r₀ = true := by
    have umem : u.toNat ∈ List.range (4*d₀).toNat := List.mem_range.mpr (by omega)
    have vmem : v₀.toNat ∈ List.range 4 := List.mem_range.mpr (by omega)
    have ucast := Int.toNat_of_nonneg ulo
    have vcast := Int.toNat_of_nonneg vlo
    have ucheck := List.all_eq_true.mp residuesChecked u.toNat umem
    simp only [ucast, accepted17, ite_true] at ucheck
    have vcheck := List.all_eq_true.mp ucheck v₀.toNat vmem
    simpa only [vcast, ← ur] using vcheck
  have root : HornerPolynomial.eval q₀ (sevenSquaredDerivativePolynomial n d₀ r₀) = 0 := by
    calc
      _ = HornerPolynomial.eval q (sevenSquaredDerivativePolynomial n d₀ r) := by
        rw [eval_sevenSquaredDerivativePolynomial _ _ _ _ dn, eval_sevenSquaredDerivativePolynomial _ _ _ _ dn, ← td]
      _ = 0 := rootAtRepresentative
  have exclude := excludesResidue_sound i j k n d₀ r₀ q₀ checked accepted root
  unfold passesAtRoot at exclude
  rw [← td,wd] at exclude
  simp [full,passing] at exclude

/-- A checked template rules out a first-to-first seed with the three
specified longer runs and that template of fixed exponents. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : sevenThreeLongTemplate i j k
      (sevenSquaredThreeTemplate i j k (sevenSquaredSignedExponents a b c d e f g)) = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  unitJones_impossible_of_checkTemplate false v a b c d e f g ha hb hc hd he hf hg
    positive i j k ij jk (fun z hz _ _ f hf => Or.inl (List.all_eq_true.mp (List.all_eq_true.mp verified z hz) f hf)) long factor

/-- A template verified by the constant-block check gives the same Jones exclusion. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template_with_constant_blocks
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : sevenThreeLongTemplateWithConstantBlocks i j k
      (sevenSquaredThreeTemplate i j k (sevenSquaredSignedExponents a b c d e f g)) = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  unitJones_impossible_of_checkTemplate true v a b c d e f g ha hb hc hd he hf hg
    positive i j k ij jk (fun z hz _ _ f hf => Or.inl (List.all_eq_true.mp (List.all_eq_true.mp verified z hz) f hf)) long factor

/-- Nonempty runs give nonzero signed exponents at each position. -/
theorem sevenSquaredSignedExponents_nonzero (a b c d e f g : KernelRun)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies) : ∀ h,
    sevenSquaredSignedExponents a b c d e f g h ≠ 0 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨a.signedCopies_ne_zero (positive _ (by simp)), b.signedCopies_ne_zero (positive _ (by simp)),
    c.signedCopies_ne_zero (positive _ (by simp)), d.signedCopies_ne_zero (positive _ (by simp)),
    e.signedCopies_ne_zero (positive _ (by simp)), f.signedCopies_ne_zero (positive _ (by simp)),
    g.signedCopies_ne_zero (positive _ (by simp)), trivial⟩

/-- A checked slice rules out a first-to-first seed with exactly the
three specified longer runs. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_slice
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : sevenThreeLongSlice i j k = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  have p_mem := sevenSquaredThreeTemplate_mem i j k w
    (sevenSquaredSignedExponents_nonzero a b c d e f g positive) short
  have p_checked := List.all_eq_true.mp verified p p_mem
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk p_checked long factor

/-- A checked batch rules out a seed whose fixed short exponent is the
one prescribed by the batch. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_batch
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (h : Fin 7) (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k) (s : Int)
    (fixed : sevenSquaredSignedExponents a b c d e f g h = s)
    (verified : sevenThreeLongSliceBatch i j k h s = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ l, l≠i → l≠j → l≠k → (sevenSquaredSignedExponents a b c d e f g l).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  have mem := template_mem_batch i j k h hi hj hk s w
    (sevenSquaredSignedExponents_nonzero a b c d e f g positive) short fixed
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk (List.all_eq_true.mp verified p mem) long factor

/-- A constant-block batch gives the same exclusion for seeds with its
prescribed short exponent. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_batch_with_constant_blocks
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (h : Fin 7) (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k) (s : Int)
    (fixed : sevenSquaredSignedExponents a b c d e f g h = s)
    (verified : sevenThreeLongSliceBatchWithConstantBlocks i j k h s = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ l, l≠i → l≠j → l≠k → (sevenSquaredSignedExponents a b c d e f g l).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  have mem := template_mem_batch i j k h hi hj hk s w
    (sevenSquaredSignedExponents_nonzero a b c d e f g positive) short fixed
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template_with_constant_blocks
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk (List.all_eq_true.mp verified p mem) long factor

/-- A constant-block slice gives the exclusion for every short-exponent
template at its three longer positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_slice_with_constant_blocks
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : sevenThreeLongSliceWithConstantBlocks i j k = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  have p_mem := sevenSquaredThreeTemplate_mem i j k w
    (sevenSquaredSignedExponents_nonzero a b c d e f g positive) short
  have p_checked := List.all_eq_true.mp verified p p_mem
  exact normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_three_long_template_with_constant_blocks
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk p_checked long factor

/-- A slice whose templates are rejected by the area and modular trace tests. -/
def sevenThreeLongResidueSlice (i j k : Fin 7) : Bool :=
  (sevenSquaredExponentTemplates (sevenSquaredThreeChoices i j k)).all (sevenThreeLongResidueTemplate i j k)

private def sevenThreeLongModFourChoices (i j k h : Fin 7) : List Int :=
  if h=i ∨ h=j ∨ h=k then [0] else [1,2,3]

/-- Check the area and both period-four traces on the short exponent residues. -/
def sevenThreeLongModFourSlice (i j k : Fin 7) : Bool :=
  (sevenSquaredExponentTemplates (sevenThreeLongModFourChoices i j k)).all
    (sevenThreeLongModFourTemplate i j k)

private theorem modFourTemplate_mem (i j k : Fin 7) (p : Shape)
    (mem : p ∈ sevenSquaredExponentTemplates (sevenSquaredThreeChoices i j k)) :
    (fun h => p h % 4) ∈ sevenSquaredExponentTemplates (sevenThreeLongModFourChoices i j k) := by
  apply mem_sevenSquaredExponentTemplates
  intro h
  have choice := sevenSquaredExponentTemplates_mem mem h
  by_cases free : h=i ∨ h=j ∨ h=k
  · have zero : p h = 0 := by simpa [sevenSquaredThreeChoices,free] using choice
    simp [sevenThreeLongModFourChoices,free,zero]
  · have values : p h = -2 ∨ p h = -1 ∨ p h = 1 ∨ p h = 2 := by
      simpa [sevenSquaredThreeChoices,free] using choice
    rcases values with value | value | value | value <;>
      simp [sevenThreeLongModFourChoices,free,value]

/-- The 81 residue templates cover the 256 signed templates. -/
theorem sevenThreeLongResidueSlice_of_modFour (i j k : Fin 7)
    (verified : sevenThreeLongModFourSlice i j k = true) : sevenThreeLongResidueSlice i j k = true := by
  apply List.all_eq_true.mpr
  intro p mem
  apply sevenThreeLongResidueTemplate_of_modFour
  exact List.all_eq_true.mp verified _ (modFourTemplate_mem i j k p mem)

private def shortLiftChoices (i j k : Fin 7) (residues : Shape) (h : Fin 7) : List Int :=
  (sevenSquaredThreeChoices i j k h).filter fun e => e % 4 == residues h

private def checkResidueTemplate (method : CurveCheck) (i j k : Fin 7) (z : Int) (residues : Shape) : Bool :=
  !sevenThreeLongModFourPossible i j k residues z ||
    (sevenSquaredExponentTemplates (shortLiftChoices i j k residues)).all fun p =>
      (sevenSquaredThreeCurves i j k p z).all (checkCurve method i j k p z)

private def groupedDifferenceCheck (method : CurveCheck) (i j k : Fin 7) (z : Int) : Bool :=
  (sevenSquaredExponentTemplates (sevenThreeLongModFourChoices i j k)).all
    (checkResidueTemplate method i j k z)

/-- For a fixed difference, test each short residue template once and
check derivatives only on the signed lifts of passing templates. -/
def sevenThreeLongDifferenceAfterModFour (i j k : Fin 7) (z : Int) : Bool :=
  groupedDifferenceCheck .derivative i j k z

/-- A grouped difference check that tests constant pairs directly. -/
def sevenThreeLongDifferenceCheckingPairs (i j k : Fin 7) (z : Int) : Bool :=
  groupedDifferenceCheck .constantPairs i j k z

/-- Check bounded degree-band representatives when the quartic vanishes identically. -/
def sevenThreeLongDifferenceWithBoundedCaps (i j k : Fin 7) (z : Int) : Bool :=
  groupedDifferenceCheck .boundedCaps i j k z

/-- Try a strict root bound and divisibility before the degree-band check. -/
def sevenThreeLongDifferenceWithTightRoots (i j k : Fin 7) (z : Int) : Bool :=
  groupedDifferenceCheck .tightRoots i j k z

private def groupedDifferenceBatch (method : CurveCheck) (i j k h : Fin 7) (z residue : Int) : Bool :=
  (sevenSquaredExponentTemplates fun a => if a = h then [residue] else sevenThreeLongModFourChoices i j k a).all
    (checkResidueTemplate method i j k z)

/-- Restrict the grouped check to a prescribed short residue. -/
def sevenThreeLongDifferenceBatchAfterModFour (i j k h : Fin 7) (z residue : Int) : Bool :=
  groupedDifferenceBatch .derivative i j k h z residue

/-- Restrict the check with constant pairs to a prescribed short residue. -/
def sevenThreeLongDifferenceBatchCheckingPairs (i j k h : Fin 7) (z residue : Int) : Bool :=
  groupedDifferenceBatch .constantPairs i j k h z residue

/-- Restrict the check with bounded degree bands to a prescribed short residue. -/
def sevenThreeLongDifferenceBatchWithBoundedCaps (i j k h : Fin 7) (z residue : Int) : Bool :=
  groupedDifferenceBatch .boundedCaps i j k h z residue

/-- A short-residue batch with the tightened root check. -/
def sevenThreeLongDifferenceBatchWithTightRoots (i j k h : Fin 7) (z residue : Int) : Bool :=
  groupedDifferenceBatch .tightRoots i j k h z residue

private theorem groupedDifferenceCheck_of_batches (method : CurveCheck) (i j k h : Fin 7) (z : Int)
    (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ r ∈ ([1,2,3] : List Int), groupedDifferenceBatch method i j k h z r = true) :
    groupedDifferenceCheck method i j k z = true := by
  apply all_templates_of_batches _ _ h
  simpa only [groupedDifferenceBatch,sevenThreeLongModFourChoices,hi,hj,hk,or_self,ite_false] using batches

/-- The three residues at a short position cover the difference check. -/
theorem sevenThreeLongDifferenceAfterModFour_of_batches (i j k h : Fin 7) (z : Int)
    (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ r ∈ ([1,2,3] : List Int), sevenThreeLongDifferenceBatchAfterModFour i j k h z r = true) :
    sevenThreeLongDifferenceAfterModFour i j k z = true :=
  groupedDifferenceCheck_of_batches .derivative i j k h z hi hj hk batches

/-- The three short-residue batches cover the check with constant pairs. -/
theorem sevenThreeLongDifferenceCheckingPairs_of_batches (i j k h : Fin 7) (z : Int)
    (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ r ∈ ([1,2,3] : List Int), sevenThreeLongDifferenceBatchCheckingPairs i j k h z r = true) :
    sevenThreeLongDifferenceCheckingPairs i j k z = true :=
  groupedDifferenceCheck_of_batches .constantPairs i j k h z hi hj hk batches

/-- The three short-residue batches cover the check with bounded degree bands. -/
theorem sevenThreeLongDifferenceWithBoundedCaps_of_batches (i j k h : Fin 7) (z : Int)
    (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ r ∈ ([1,2,3] : List Int), sevenThreeLongDifferenceBatchWithBoundedCaps i j k h z r = true) :
    sevenThreeLongDifferenceWithBoundedCaps i j k z = true :=
  groupedDifferenceCheck_of_batches .boundedCaps i j k h z hi hj hk batches

/-- The three short-residue batches cover the tightened root check. -/
theorem sevenThreeLongDifferenceWithTightRoots_of_batches (i j k h : Fin 7) (z : Int)
    (hi : h ≠ i) (hj : h ≠ j) (hk : h ≠ k)
    (batches : ∀ r ∈ ([1,2,3] : List Int), sevenThreeLongDifferenceBatchWithTightRoots i j k h z r = true) :
    sevenThreeLongDifferenceWithTightRoots i j k z = true :=
  groupedDifferenceCheck_of_batches .tightRoots i j k h z hi hj hk batches

private theorem unitJones_impossible_of_groupedDifference (method : CurveCheck)
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : let w := sevenSquaredSignedExponents a b c d e f g
      ∀ z ∈ ([0,1] : List Int), z = w 0-w 1+w 2-w 3+w 4-w 5+w 6 →
        groupedDifferenceCheck method i j k z = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  apply unitJones_impossible_of_checkTemplate true v a b c d e f g ha hb hc hd he hf hg
    positive i j k ij jk _ long factor
  intro w p z zMem difference unit
  let residues : Shape := fun h => p h % 4
  have pMem := sevenSquaredThreeTemplate_mem i j k w
    (sevenSquaredSignedExponents_nonzero a b c d e f g positive) short
  have liftMem : p ∈ sevenSquaredExponentTemplates (shortLiftChoices i j k residues) := by
    apply mem_sevenSquaredExponentTemplates
    intro h
    exact List.mem_filter.mpr ⟨sevenSquaredExponentTemplates_mem pMem h,by simp [residues]⟩
  have groupCheck := List.all_eq_true.mp (verified z zMem difference) residues (modFourTemplate_mem i j k p pMem)
  have possible : sevenThreeLongModFourPossible i j k residues z = true := by
    rw [difference]
    exact sevenThreeLongModFourPossible_of_unitJones v a b c d e f g ha hb hc hd he hf hg
      positive i j k ij jk factor unit
  simp only [checkResidueTemplate,possible,Bool.not_true,Bool.false_or] at groupCheck
  have liftCheck := List.all_eq_true.mp groupCheck p liftMem
  intro curve curveMem
  exact checkCurve_cases method i j k p z curve (List.all_eq_true.mp liftCheck curve curveMem)

/-- Checks grouped by short residues give the same obstruction for every
first-to-first seed with exactly the specified three longer runs. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_after_modFour_at_difference
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : let w := sevenSquaredSignedExponents a b c d e f g
      ∀ z ∈ ([0,1] : List Int), z = w 0-w 1+w 2-w 3+w 4-w 5+w 6 →
        sevenThreeLongDifferenceAfterModFour i j k z = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  unitJones_impossible_of_groupedDifference .derivative
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk verified long short factor

/-- Checking both differences covers all nonempty first-to-first seeds in the slice. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_after_modFour
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : ∀ z ∈ ([0,1] : List Int), sevenThreeLongDifferenceAfterModFour i j k z = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  normalized_fifthPower_not_unitJones_of_seven_squared_runs_after_modFour_at_difference
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk
    (fun z hz _ => verified z hz) long short factor

/-- Checking both differences with direct checks of constant pairs gives
the Jones obstruction for the three chosen longer positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_checking_pairs
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : ∀ z ∈ ([0,1] : List Int), sevenThreeLongDifferenceCheckingPairs i j k z = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  unitJones_impossible_of_groupedDifference .constantPairs
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk
    (fun z hz _ => verified z hz) long short factor

/-- The check with bounded degree bands gives the Jones obstruction for
the three chosen longer positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_with_bounded_caps
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : ∀ z ∈ ([0,1] : List Int), sevenThreeLongDifferenceWithBoundedCaps i j k z = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  unitJones_impossible_of_groupedDifference .boundedCaps
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk
    (fun z hz _ => verified z hz) long short factor

/-- The tighter integer-root check gives the Jones obstruction for
the three chosen longer positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_with_tight_roots
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : ∀ z ∈ ([0,1] : List Int), sevenThreeLongDifferenceWithTightRoots i j k z = true)
    (long : let w := sevenSquaredSignedExponents a b c d e f g
      2 < (w i).natAbs ∧ 2 < (w j).natAbs ∧ 2 < (w k).natAbs)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient :=
  unitJones_impossible_of_groupedDifference .tightRoots
    v a b c d e f g ha hb hc hd he hf hg positive i j k ij jk
    (fun z hz _ => verified z hz) long short factor

/-- A checked residue slice excludes unit Jones for every nonempty
first-to-first seed with short exponents outside the three given positions. -/
theorem normalized_fifthPower_not_unitJones_of_seven_squared_runs_of_residue_slice
    (v : BraidWord 3) (a b c d e f g : KernelRun)
    (ha : a.second = false) (hb : b.second = true) (hc : c.second = false)
    (hd : d.second = true) (he : e.second = false) (hf : f.second = true) (hg : g.second = false)
    (positive : ∀ s ∈ [a,b,c,d,e,f,g], 0 < s.copies)
    (i j k : Fin 7) (ij : i.val < j.val) (jk : j.val < k.val)
    (verified : sevenThreeLongResidueSlice i j k = true)
    (short : ∀ h, h≠i → h≠j → h≠k → (sevenSquaredSignedExponents a b c d e f g h).natAbs ≤ 2)
    (factor : ArtinWord.ofWord v = ArtinWord.ofWord (squaredRunsSeed [a,b,c,d,e,f,g])) :
    jonesCoefficient ⟨3,addSignedFullTwists (-2) (List.replicate 5 v).flatten⟩ ≠ oneCoefficient := by
  intro unit
  let w := sevenSquaredSignedExponents a b c d e f g
  let p := sevenSquaredThreeTemplate i j k w
  have p_mem := sevenSquaredThreeTemplate_mem i j k w
    (sevenSquaredSignedExponents_nonzero a b c d e f g positive) short
  have rejected := List.all_eq_true.mp verified p p_mem
  have possible := sevenThreeLongResidueTemplate_of_unitJones v a b c d e f g ha hb hc hd he hf hg
    positive i j k ij jk factor unit
  rw [possible] at rejected
  contradiction

end Jones.TL₄.FoldKernelTransfer
