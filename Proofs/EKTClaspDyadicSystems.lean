import Proofs.DyadicShiftSystems
import Proofs.EKTClaspTripleProfiles

/-!
The normalized evaluation at two is zero after subtracting the target
exactly when a finite system of dyadic merge equations holds.
-/

namespace Jones.EKT

open SparseLaurent Lean.Grind

private def dyadicSummands (key : List Int) (a b c w : Int) : List (DyadicShift.Term ClaspSpectralTerm) :=
  claspSpectralTerms.map fun term =>
    ⟨term, (claspSpectralWeight a b c w term * claspSiteSpectralInteger key term : Int)⟩

private theorem scale_sum (terms : List ι) (f : ι → Rat) (scale : Rat) :
    (terms.map fun term => scale * f term).sum = scale * (terms.map f).sum := by
  induction terms with
  | nil => simp only [List.map_nil,List.sum_nil,Rat.mul_zero]
  | cons term rest ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    grind

theorem claspAtSites_dyadic_value_zero_iff (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (writhe : Int) :
    let a := twistWrithe left
    let b := twistWrithe middle
    let c := twistWrithe right
    DyadicShift.value (dyadicSummands (claspSiteTripleProfileKey p q r) a b c writhe)
      (claspSpectralShift a b c writhe) = 0 ↔
      evaluate 2 ((claspAtSites p q r).normalized left middle right writhe) = 1 := by
  let a := twistWrithe left
  let b := twistWrithe middle
  let c := twistWrithe right
  let weights := claspSpectralWeight a b c writhe
  let shifts := claspSpectralShift a b c writhe
  let clasp := claspAtSites p q r
  let summand (term : ClaspSpectralTerm) : Rat :=
    (weights term : Rat) * (2 : Rat)^shifts term * evaluate 2 (clasp.numerator term)
  have evaluateDyadic :
      DyadicShift.value (dyadicSummands (claspSiteTripleProfileKey p q r) a b c writhe) shifts =
        (2 : Rat)^66 * (claspSpectralTerms.map summand).sum := by
    rw [dyadicSummands,DyadicShift.value_intCoefficients,← scale_sum]
    congr 1
    apply List.map_congr_left
    intro term _
    rw [Rat.intCast_mul,claspSiteSpectralInteger_cast p q r pq qr]
    simp only [summand,weights,clasp]
    grind
  change DyadicShift.value (dyadicSummands (claspSiteTripleProfileKey p q r) a b c writhe) shifts = 0 ↔
    evaluate 2 (clasp.normalized left middle right writhe) = 1
  rw [evaluateDyadic, Rat.mul_eq_zero]
  have scale : (2 : Rat)^66 ≠ 0 := by decide +kernel
  simp only [scale,false_or]
  exact (clasp.evaluate_eq_one_iff_spectralSum left middle right writhe 2 (by decide)).symm

private def parityDivisor (row : TwistEquation) : Int :=
  2 * (Int.gcd row.first (Int.gcd row.second row.third : Int) : Int)

private theorem parityDivisor_dvd_of_solution (row : TwistEquation) (a b c a' b' c' : Int)
    (ha : a%2 = a'%2) (hb : b%2 = b'%2) (hc : c%2 = c'%2) (zero : row.value a b c = 0) :
    parityDivisor row ∣ row.value a' b' c' := by
  let inner : Int := Int.gcd row.second row.third
  let divisor : Int := Int.gcd row.first inner
  obtain ⟨i,hi⟩ : divisor ∣ row.first := Int.gcd_dvd_left _ _
  have dividesInner : divisor ∣ inner := Int.gcd_dvd_right _ _
  obtain ⟨j,hj⟩ : divisor ∣ row.second := Int.dvd_trans dividesInner (Int.gcd_dvd_left _ _)
  obtain ⟨k,hk⟩ : divisor ∣ row.third := Int.dvd_trans dividesInner (Int.gcd_dvd_right _ _)
  let dx := (a'-a)/2
  let dy := (b'-b)/2
  let dz := (c'-c)/2
  have x : a' = a + 2*dx := by dsimp [dx]; omega
  have y : b' = b + 2*dy := by dsimp [dy]; omega
  have z : c' = c + 2*dz := by dsimp [dz]; omega
  refine ⟨i*dx + j*dy + k*dz,?_⟩
  change row.value a' b' c' = (2 * divisor) * _
  simp only [TwistEquation.value, x,y,z,hi,hj,hk] at zero ⊢
  grind

private def keepDyadicEquations (key : List Int) (a b c : Int) (writhe : TwistEquation)
    (equations : List (ShiftEquation ClaspSpectralTerm)) : Bool :=
  let rows := equations.map (claspEquationRowWithWrithe writhe)
  if rows.all (fun row => row.value a b c % parityDivisor row == 0) &&
      keepClaspEquationsWithWrithe writhe equations then
    match TwistEquation.intersectionOfRows? rows with
    | none => true
    | some (x,y,z) =>
      x%2 == a%2 && y%2 == b%2 && z%2 == c%2 && rows.all (fun row => row.value x y z == 0) &&
        let w := writhe.value x y z
        decide (DyadicShift.value (dyadicSummands key x y z w) (claspSpectralShift x y z w) = 0)
  else false

private theorem keepDyadicEquations_sound (key : List Int) (a b c a' b' c' : Int) (writhe : TwistEquation)
    (equations : List (ShiftEquation ClaspSpectralTerm))
    (ha : a%2 = a'%2) (hb : b%2 = b'%2) (hc : c%2 = c'%2)
    (holds : ∀ eq ∈ equations, eq.Holds (claspSpectralShift a b c (writhe.value a b c)))
    (zero : DyadicShift.value (dyadicSummands key a b c (writhe.value a b c))
      (claspSpectralShift a b c (writhe.value a b c)) = 0) :
    keepDyadicEquations key a' b' c' writhe equations = true := by
  have consistent := keepClaspEquationsWithWrithe_sound a b c writhe equations holds
  have allRows (row : TwistEquation) (mem : row ∈ equations.map (claspEquationRowWithWrithe writhe)) :
      row.value a b c = 0 := by
    obtain ⟨eq,included,rfl⟩ := List.mem_map.mp mem
    exact (claspEquationRowWithWrithe_iff _ _ _ _ _).mpr (holds eq included)
  have allRowsCheck : (equations.map (claspEquationRowWithWrithe writhe)).all
      (fun row => row.value a b c == 0) = true :=
    List.all_eq_true.mpr (fun row mem => beq_iff_eq.mpr (allRows row mem))
  have congruent : (equations.map (claspEquationRowWithWrithe writhe)).all
      (fun row => row.value a' b' c' % parityDivisor row == 0) = true :=
    List.all_eq_true.mpr (fun row mem =>
      beq_iff_eq.mpr (Int.emod_eq_zero_of_dvd
        (parityDivisor_dvd_of_solution row a b c a' b' c' ha hb hc (allRows row mem))))
  rw [keepDyadicEquations, ite_eq_left (Bool.and_eq_true_iff.mpr ⟨congruent,consistent⟩)]
  dsimp only
  split
  · rfl
  · rename_i x y z found
    have same := TwistEquation.intersectionOfRows_eq _ (x,y,z) a b c found allRows
    obtain ⟨rfl,rest⟩ := Prod.mk.inj same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rest
    simp [ha,hb,hc,allRowsCheck,zero]

/-- At fixed parities, the evaluated profile and affine writhe determine
a finite union of systems of shift equations. -/
def claspDyadicSystems (key : List Int) (a b c : Int) (writhe : TwistEquation) :
    List (List (ShiftEquation ClaspSpectralTerm)) :=
  let terms := dyadicSummands key a b c (writhe.value a b c)
  DyadicShift.zeroSystemsWith spectralRank (keepDyadicEquations key a b c writhe)
    (impliedClaspEquationWithWrithe writhe) terms.length [] terms

theorem claspAtSites_evaluate_two_eq_one_iff_system (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (writhe : TwistEquation) (a b c : Int)
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2) :
    let x := twistWrithe left
    let y := twistWrithe middle
    let z := twistWrithe right
    let w := writhe.value x y z
    evaluate 2 ((claspAtSites p q r).normalized left middle right w) = 1 ↔
      ∃ eqs ∈ claspDyadicSystems (claspSiteTripleProfileKey p q r) a b c writhe, ∀ eq ∈ eqs, eq.Holds
        (claspSpectralShift x y z w) := by
  let x := twistWrithe left
  let y := twistWrithe middle
  let z := twistWrithe right
  let w := writhe.value x y z
  let key := claspSiteTripleProfileKey p q r
  let shifts := claspSpectralShift x y z w
  have hw : w % 2 = writhe.value a b c % 2 := value_mod_two_congr writhe x y z a b c ha hb hc
  have weights := claspSpectralWeight_eq_of_parity x y z w a b c (writhe.value a b c) ha hb hc hw
  change _ ↔ ∃ eqs ∈ claspDyadicSystems key a b c writhe, ∀ eq ∈ eqs, eq.Holds shifts
  have spec := claspAtSites_dyadic_value_zero_iff p q r pq qr left middle right w
  dsimp only at spec
  have payload : dyadicSummands key x y z w = dyadicSummands key a b c (writhe.value a b c) := by
    unfold dyadicSummands
    rw [weights]
  have evaluated : evaluate 2 ((claspAtSites p q r).normalized left middle right w) = 1 ↔
      DyadicShift.value (dyadicSummands key a b c (writhe.value a b c)) shifts = 0 := by
    rw [← spec]
    change DyadicShift.value (dyadicSummands key x y z w) shifts = 0 ↔ _
    rw [payload]
  constructor
  · intro unit
    have zero := evaluated.mp unit
    have keepSound (equations : List (ShiftEquation ClaspSpectralTerm))
        (holds : ∀ eq ∈ equations, eq.Holds shifts) :
        keepDyadicEquations key a b c writhe equations = true :=
      keepDyadicEquations_sound key x y z a b c writhe equations ha hb hc holds
        (spec.mpr unit)
    apply (DyadicShift.zeroSystemsWith_iff _ _ _ shifts keepSound
      (impliedClaspEquationWithWrithe_sound x y z writhe) _ [] _ (Nat.le_refl _)).mpr
    exact ⟨by simp,zero⟩
  · intro found
    unfold claspDyadicSystems at found
    -- Every returned system is sound even when the pruning rule is ignored.
    apply evaluated.mpr
    exact (DyadicShift.zeroSystemsWith_iff _ (fun _ => true) _ shifts (fun _ _ => rfl)
      (impliedClaspEquationWithWrithe_sound x y z writhe) _ [] _ (Nat.le_refl _)).mp
      (by
        obtain ⟨eqs,mem,holds⟩ := found
        exact ⟨eqs,DyadicShift.zeroSystemsWith_subset _ _ _ (by simp) _ _ _ _ mem,holds⟩) |>.2

/-- Check only whether the dyadic merge search returns any system. -/
def claspDyadicHasSystem (key : List Int) (a b c : Int) (writhe : TwistEquation) : Bool :=
  let terms := dyadicSummands key a b c (writhe.value a b c)
  DyadicShift.hasZeroSystemWith spectralRank (keepDyadicEquations key a b c writhe)
    (impliedClaspEquationWithWrithe writhe) terms.length [] terms

theorem claspDyadicHasSystem_iff (key : List Int) (a b c : Int) (writhe : TwistEquation) :
    claspDyadicHasSystem key a b c writhe = true ↔ ∃ result, result ∈ claspDyadicSystems key a b c writhe :=
  DyadicShift.hasZeroSystemWith_iff _ _ _ _ _ _

abbrev ClaspDyadicClass := TwistPoint × TwistEquation

/-- The parity classes whose propagated bottom directions fit the clasp. -/
def TripleTwistClasp.compatibleDyadicClasses (clasp : TripleTwistClasp) (top : ClaspDirections) :
    List ClaspDyadicClass :=
  parityClasses.filterMap fun (a,b,c) =>
    let bottom := (clasp.twistEntryDirections top a b c).2.2.2
    if claspEndsPair bottom then some ((a,b,c),clasp.orientedWritheForm top claspBoxWrithe a b c)
    else none

def TripleTwistClasp.representativeDyadicClasses (clasp : TripleTwistClasp) :
    List ClaspDyadicClass :=
  clasp.compatibleDyadicClasses (claspPairedDirections true true) ++
    clasp.compatibleDyadicClasses (claspPairedDirections true false)

def claspDyadicHasSystemInClasses (key : List Int)
    (classes : List ClaspDyadicClass) : Bool :=
  classes.any fun ((a,b,c),writhe) => claspDyadicHasSystem key a b c writhe

/-- Check the two representative top orientations and their compatible
parity classes for a surviving exact evaluation system at two. -/
def claspAtSitesHasDyadicUnit (p q r : ClaspSite) : Bool :=
  claspDyadicHasSystemInClasses (claspSiteTripleProfileKey p q r)
    (claspAtSites p q r).representativeDyadicClasses

private theorem fixedTop_has_dyadic_class (p q r : ClaspSite)
    (left middle right : List Sign) (top : ClaspDirections)
    (bottomFits : claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2)
    (unit : orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient) :
    ∃ writhe, ((twistWrithe left % 2,twistWrithe middle % 2,twistWrithe right % 2),writhe) ∈
        (claspAtSites p q r).compatibleDyadicClasses top ∧
      coefficient ((claspAtSites p q r).normalized left middle right
        (writhe.value (twistWrithe left) (twistWrithe middle) (twistWrithe right))) = oneCoefficient := by
  let clasp := claspAtSites p q r
  let a := twistWrithe left % 2
  let b := twistWrithe middle % 2
  let c := twistWrithe right % 2
  let writhe := clasp.orientedWritheForm top claspBoxWrithe a b c
  have ha : twistWrithe left % 2 = a % 2 := by simp [a]
  have hb : twistWrithe middle % 2 = b % 2 := by simp [b]
  have hc : twistWrithe right % 2 = c % 2 := by simp [c]
  have ends := (clasp.orientClaspWord_eq top claspBoxWrithe left middle right a b c ha hb hc).1
  have fromClass : ((a,b,c),writhe) ∈ clasp.compatibleDyadicClasses top := by
    refine List.mem_filterMap.mpr ⟨(a,b,c),parityClass_mem _ _ _,?_⟩
    have compatible : claspEndsPair (clasp.twistEntryDirections top a b c).2.2.2 := by
      rw [← ends]
      exact bottomFits
    change (if claspEndsPair (clasp.twistEntryDirections top a b c).2.2.2 then
      some ((a,b,c),writhe) else none) = some ((a,b,c),writhe)
    exact ite_eq_left compatible
  refine ⟨writhe,fromClass,?_⟩
  have exactW := clasp.orientedClaspWrithe_eq top left middle right a b c ha hb hc
  change orientedClaspJones (clasp.word left middle right) top = oneCoefficient at unit
  unfold orientedClaspJones at unit
  rw [exactW,claspDiagramBracket_eq] at unit
  exact unit

/-- A unit-Jones oriented clasp is unit in one of the representative classes
at the parities of its three twist lengths. -/
theorem claspAtSites_unit_has_dyadic_class (p q r : ClaspSite)
    (left middle right : List Sign) (top : ClaspDirections)
    (topFits : claspEndsPair top)
    (bottomFits : claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2)
    (unit : orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient) :
    ∃ writhe, ((twistWrithe left % 2,twistWrithe middle % 2,twistWrithe right % 2),writhe) ∈
        (claspAtSites p q r).representativeDyadicClasses ∧
      coefficient ((claspAtSites p q r).normalized left middle right
        (writhe.value (twistWrithe left) (twistWrithe middle) (twistWrithe right))) = oneCoefficient := by
  obtain ⟨other, represented⟩ := claspPairedDirections_complete top topFits
  suffices existsClass : ∃ writhe,
      ((twistWrithe left % 2,twistWrithe middle % 2,twistWrithe right % 2),writhe) ∈
        (claspAtSites p q r).compatibleDyadicClasses (claspPairedDirections true other) ∧
      coefficient ((claspAtSites p q r).normalized left middle right
        (writhe.value (twistWrithe left) (twistWrithe middle) (twistWrithe right))) = oneCoefficient by
    obtain ⟨writhe,member,polynomial⟩ := existsClass
    refine ⟨writhe,?_,polynomial⟩
    apply List.mem_append.mpr
    cases other
    · exact Or.inr member
    · exact Or.inl member
  rcases represented with same | reverse
  · rw [← same]
    exact fixedTop_has_dyadic_class p q r left middle right top bottomFits unit
  · rw [← reverse]
    apply fixedTop_has_dyadic_class p q r left middle right
    · rw [orientClaspWord_reverse]
      exact claspEndsPair_reverse _ bottomFits
    · rw [orientedClaspJones_reverse]
      exact unit

/-- A normalized clasp that is unit at every parameter is unit at two. -/
theorem TripleTwistClasp.evaluate_two_of_unit (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int)
    (polynomial : coefficient (clasp.normalized left middle right writhe) = oneCoefficient) :
    evaluate 2 (clasp.normalized left middle right writhe) = 1 := by
  rw [show (1 : Rat) = evaluate 2 [(0,1)] by decide +kernel]
  apply evaluate_congr
  intro e
  rw [congrFun polynomial e]
  simp [coefficient,oneCoefficient]

/-- A unit-Jones oriented clasp must pass the exact dyadic system check. -/
theorem claspAtSites_unit_has_dyadic_system (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (top : ClaspDirections)
    (topFits : claspEndsPair top)
    (bottomFits : claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2)
    (unit : orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient) :
    claspAtSitesHasDyadicUnit p q r = true := by
  obtain ⟨writhe,fromClass,polynomial⟩ :=
    claspAtSites_unit_has_dyadic_class p q r left middle right top topFits bottomFits unit
  have atTwo := (claspAtSites p q r).evaluate_two_of_unit left middle right _ polynomial
  obtain ⟨system,member,_⟩ :=
    (claspAtSites_evaluate_two_eq_one_iff_system p q r pq qr left middle right writhe
      (twistWrithe left % 2) (twistWrithe middle % 2) (twistWrithe right % 2)
      (by simp) (by simp) (by simp)).mp atTwo
  exact List.any_eq_true.mpr ⟨(_,writhe),fromClass,(claspDyadicHasSystem_iff _ _ _ _ _).mpr ⟨system,member⟩⟩

end Jones.EKT
