import Proofs.EKTClaspDyadicSystems

/-! Extract twist lengths from full-rank parameter-two systems, then
check their Laurent polynomials by transfer through the clasp. -/

namespace Jones.EKT

open SparseLaurent

/-- Extract the distinct integer points of the dyadic systems when each
system determines all three lengths. -/
def claspDyadicPoints? (key : List Int) (a b c : Int) (writhe : TwistEquation) :
    Option (List TwistPoint) :=
  let systems := claspDyadicSystems key a b c writhe
  (fullRankPoints (systems.map (List.map (claspEquationRowWithWrithe writhe)))).map fun points =>
    (points.filter (parityMatches a b c)).eraseDups

private theorem claspDyadicPoints_parity (key : List Int) (a b c : Int) (writhe : TwistEquation)
    {points : List TwistPoint} (found : claspDyadicPoints? key a b c writhe = some points)
    {point : TwistPoint} (member : point ∈ points) : parityMatches a b c point = true := by
  unfold claspDyadicPoints? at found
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp found
  exact (List.mem_filter.mp (List.mem_eraseDups.mp member)).2

theorem claspAtSites_evaluate_two_iff_mem_dyadicPoints (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (writhe : TwistEquation) (a b c : Int)
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2) {points : List TwistPoint}
    (found : claspDyadicPoints? (claspSiteTripleProfileKey p q r) a b c writhe = some points) :
    let x := twistWrithe left
    let y := twistWrithe middle
    let z := twistWrithe right
    evaluate 2 ((claspAtSites p q r).normalized left middle right (writhe.value x y z)) = 1 ↔
      (x,y,z) ∈ points := by
  have equivalent := claspAtSites_evaluate_two_eq_one_iff_system p q r pq qr left middle right writhe a b c ha hb hc
  dsimp only at equivalent ⊢
  rw [equivalent]
  unfold claspDyadicPoints? at found
  obtain ⟨raw,full,rfl⟩ := Option.map_eq_some_iff.mp found
  have parity : parityMatches a b c (twistWrithe left,twistWrithe middle,twistWrithe right) = true := by
    simp [parityMatches,ha,hb,hc]
  simp only [List.mem_eraseDups,List.mem_filter,parity,and_true,fullRankPoints_spec full]
  constructor
  · rintro ⟨system,member,holds⟩
    refine ⟨_,List.mem_map.mpr ⟨system,member,rfl⟩,?_⟩
    simpa only [TwistEquation.holdsAt, List.forall_mem_map, claspEquationRowWithWrithe_iff] using holds
  · rintro ⟨rows,member,holds⟩
    obtain ⟨system,mem,rfl⟩ := List.mem_map.mp member
    refine ⟨system,mem,?_⟩
    simpa only [TwistEquation.holdsAt, List.forall_mem_map, claspEquationRowWithWrithe_iff] using holds

/-- A word of one sign with the given signed twist length. -/
def signedTwist (length : Int) : List Sign :=
  List.replicate length.natAbs (if length < 0 then .negative else .positive)

theorem twistWrithe_signedTwist (length : Int) : twistWrithe (signedTwist length) = length := by
  cases length with
  | ofNat n =>
    have nonnegative : ¬ ((n : Int) < 0) := by omega
    simp [twistWrithe,signedTwist,Sign.exponent,List.sum_replicate_int,nonnegative]
  | negSucc n =>
    simp [twistWrithe,signedTwist,Sign.exponent,List.sum_replicate_int] <;> omega

private def checkUnitPolynomial (poly : Polynomial) : Bool :=
  coefficient poly 0 == 1 && poly.all (fun (e,_) => e == 0 || coefficient poly e == 0)

private theorem checkUnitPolynomial_iff (poly : Polynomial) :
    checkUnitPolynomial poly = true ↔ coefficient poly = oneCoefficient := by
  simp only [checkUnitPolynomial,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
  constructor
  · intro ⟨atZero,rest⟩
    funext e
    by_cases zero : e = 0
    · simpa [zero,oneCoefficient] using atZero
    rw [oneCoefficient,ite_eq_right zero]
    by_cases present : e ∈ poly.map Prod.fst
    · obtain ⟨⟨d,a⟩,member,rfl⟩ := List.mem_map.mp present
      simpa [zero] using rest (d,a) member
    · exact coefficient_eq_zero_of_absent poly e present
  · intro unit
    refine ⟨by simp [unit,oneCoefficient],?_⟩
    rintro ⟨e,a⟩ _
    by_cases zero : e = 0 <;> simp [unit,oneCoefficient,zero]

/-- Check the normalized Laurent polynomial using the fourteen-state
transfer on a representative word of the given signed lengths. -/
def TripleTwistClasp.checkUnitByTransfer (clasp : TripleTwistClasp) (x y z writhe : Int) : Bool :=
  let word := clasp.word (signedTwist x) (signedTwist y) (signedTwist z)
  checkUnitPolynomial (addShift [] (claspBracketFast word clasp.leftBox clasp.rightBox)
    (-3*writhe) (Khovanov.paritySign writhe))

theorem TripleTwistClasp.unit_iff_checkUnitByTransfer (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      clasp.checkUnitByTransfer (twistWrithe left) (twistWrithe middle) (twistWrithe right) writhe = true := by
  let first := signedTwist (twistWrithe left)
  let second := signedTwist (twistWrithe middle)
  let third := signedTwist (twistWrithe right)
  let word := clasp.word first second third
  have normalized :
      coefficient (addShift [] (claspBracketFast word clasp.leftBox clasp.rightBox)
        (-3*writhe) (Khovanov.paritySign writhe)) =
      coefficient (clasp.normalized first second third writhe) := by
    funext e
    simp only [TripleTwistClasp.normalized,coefficient_addShift,claspBracketFast_correct,word]
  rw [TripleTwistClasp.checkUnitByTransfer,checkUnitPolynomial_iff,normalized,
    clasp.unit_iff_checkUnit left middle right writhe,clasp.unit_iff_checkUnit first second third writhe]
  simp [first,second,third,twistWrithe_signedTwist]

/-- Keep the points in a parity class whose full Laurent test passes. -/
def TripleTwistClasp.filterUnitPoints (clasp : TripleTwistClasp) (writhe : TwistEquation)
    (points : List TwistPoint) : List TwistPoint :=
  points.filter fun (x,y,z) => clasp.checkUnitByTransfer x y z (writhe.value x y z)

/-- Classify the unit points if every compatible dyadic system is full rank. -/
def claspAtSitesUnitPoints? (p q r : ClaspSite) : Option (List TwistPoint) :=
  let clasp := claspAtSites p q r
  let key := claspSiteTripleProfileKey p q r
  collectPoints (fun ((a,b,c),writhe) =>
    (claspDyadicPoints? key a b c writhe).map (clasp.filterUnitPoints writhe)) clasp.representativeDyadicClasses

theorem claspAtSites_unit_mem_unitPoints (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) (top : ClaspDirections)
    (topFits : claspEndsPair top)
    (bottomFits : claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2)
    (unit : orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient)
    {points : List TwistPoint} (found : claspAtSitesUnitPoints? p q r = some points) :
    (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  let x := twistWrithe left
  let y := twistWrithe middle
  let z := twistWrithe right
  let clasp := claspAtSites p q r
  obtain ⟨writhe,member,polynomial⟩ :=
    claspAtSites_unit_has_dyadic_class p q r left middle right top topFits bottomFits unit
  unfold claspAtSitesUnitPoints? at found
  refine (collectPoints_spec _ found (x,y,z)).mpr ⟨((x % 2,y % 2,z % 2),writhe),member,?_⟩
  obtain ⟨selected,finished⟩ := collectPoints_has_points _ found _ member
  refine ⟨selected,finished,?_⟩
  obtain ⟨candidates,dyadic,rfl⟩ := Option.map_eq_some_iff.mp finished
  apply List.mem_filter.mpr
  refine ⟨?_,(clasp.unit_iff_checkUnitByTransfer left middle right _).mp polynomial⟩
  apply (claspAtSites_evaluate_two_iff_mem_dyadicPoints p q r pq qr left middle right writhe
    (x % 2) (y % 2) (z % 2) (by simp [x]) (by simp [y]) (by simp [z]) dyadic).mp
  exact clasp.evaluate_two_of_unit left middle right _ polynomial

/-- A completed list classifies the three net lengths for unit Jones among
orientations compatible with both clasp ends. -/
theorem claspAtSites_mem_unitPoints_iff (p q r : ClaspSite)
    (pq : p.1.val ≤ q.1.val) (qr : q.1.val ≤ r.1.val)
    (left middle right : List Sign) {points : List TwistPoint}
    (found : claspAtSitesUnitPoints? p q r = some points) :
    (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points ↔
      ∃ top : ClaspDirections, claspEndsPair top ∧
        claspEndsPair (orientClaspWord ((claspAtSites p q r).word left middle right) top).2 ∧
        orientedClaspJones ((claspAtSites p q r).word left middle right) top = oneCoefficient := by
  let clasp := claspAtSites p q r
  let point := (twistWrithe left,twistWrithe middle,twistWrithe right)
  constructor
  · intro member
    have collected := found
    unfold claspAtSitesUnitPoints? at collected
    obtain ⟨⟨parities,writhe⟩,cls,filtered,finished,inFiltered⟩ := (collectPoints_spec _ collected point).mp member
    obtain ⟨candidates,dyadic,rfl⟩ := Option.map_eq_some_iff.mp finished
    obtain ⟨inDyadic,passed⟩ := List.mem_filter.mp inFiltered
    have located : ∃ other : Bool, (parities,writhe) ∈
        clasp.compatibleDyadicClasses (claspPairedDirections true other) := by
      rcases List.mem_append.mp cls with first | second
      · exact ⟨true,first⟩
      · exact ⟨false,second⟩
    obtain ⟨other,compatible⟩ := located
    let top := claspPairedDirections true other
    obtain ⟨⟨a,b,c⟩,_,chosen⟩ := List.mem_filterMap.mp compatible
    dsimp only at chosen
    by_cases fits : claspEndsPair (clasp.twistEntryDirections top a b c).2.2.2
    · rw [ite_eq_left fits] at chosen
      have fields := Prod.mk.inj (Option.some.inj chosen)
      obtain ⟨rfl,rfl⟩ := fields
      have parity := claspDyadicPoints_parity _ _ _ _ _ dyadic inDyadic
      simp only [parityMatches,Bool.and_eq_true,beq_iff_eq,point] at parity
      obtain ⟨⟨ha,hb⟩,hc⟩ := parity
      refine ⟨top,?_,?_,?_⟩
      · cases other <;> decide +kernel
      · rw [(clasp.orientClaspWord_eq top claspBoxWrithe left middle right a b c ha hb hc).1]
        exact fits
      · have unit := (clasp.unit_iff_checkUnitByTransfer left middle right _).mpr passed
        rw [← clasp.orientedClaspWrithe_eq top left middle right a b c ha hb hc] at unit
        simpa only [orientedClaspJones,TripleTwistClasp.normalized,claspDiagramBracket_eq,clasp,claspAtSites] using unit
    · simp [top,fits] at chosen
  · rintro ⟨top,topFits,bottomFits,unit⟩
    exact claspAtSites_unit_mem_unitPoints p q r pq qr left middle right top topFits bottomFits unit found

end Jones.EKT
