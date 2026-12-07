import Proofs.EKTClaspMergeSystems

/-! Extract every net twist triple at a fixed writhe when the surviving
affine systems all have three independent coefficient rows. -/

namespace Jones.EKT

open SparseLaurent

abbrev TwistPoint := Int × Int × Int

def TwistEquation.holdsAt (row : TwistEquation) (point : TwistPoint) : Prop :=
  row.value point.1 point.2.1 point.2.2 = 0

private def rowsCheck (rows : List TwistEquation) (point : TwistPoint) : Bool :=
  rows.all fun row => row.value point.1 point.2.1 point.2.2 == 0

private theorem rowsCheck_iff (rows : List TwistEquation) (point : TwistPoint) :
    rowsCheck rows point = true ↔ ∀ row ∈ rows, row.holdsAt point := by
  simp only [rowsCheck, List.all_eq_true, beq_iff_eq, TwistEquation.holdsAt]

/-- Collect the integer solutions when every system has full rank. -/
def fullRankPoints : List (List TwistEquation) → Option (List TwistPoint)
  | [] => some []
  | rows :: rest =>
    match TwistEquation.intersectionOfRows? rows, fullRankPoints rest with
    | some point, some points => some (if rowsCheck rows point then point :: points else points)
    | _, _ => none

private theorem exists_mem_cons {α : Type} {p : α → Prop} {first : α} {rest : List α} :
    (∃ x ∈ first :: rest, p x) ↔ p first ∨ ∃ x ∈ rest, p x := by
  constructor
  · rintro ⟨x, member, holds⟩
    rcases List.mem_cons.mp member with rfl | in_rest
    · exact .inl holds
    · exact .inr ⟨x,in_rest,holds⟩
  · rintro (holds | ⟨x, member, holds⟩)
    · exact ⟨first,List.mem_cons_self,holds⟩
    · exact ⟨x,List.mem_cons_of_mem _ member,holds⟩

theorem fullRankPoints_spec {systems : List (List TwistEquation)} {points : List TwistPoint}
    (finished : fullRankPoints systems = some points) (point : TwistPoint) :
    point ∈ points ↔ ∃ rows ∈ systems, ∀ row ∈ rows, row.holdsAt point := by
  induction systems generalizing points with
  | nil => simp_all [fullRankPoints]
  | cons rows tail ih =>
    cases found : TwistEquation.intersectionOfRows? rows with
    | none => simp [fullRankPoints, found] at finished
    | some candidate =>
      cases more : fullRankPoints tail with
      | none => simp [fullRankPoints, found, more] at finished
      | some remaining =>
        have thisSystem :
            (∀ row ∈ rows, row.holdsAt point) ↔ point = candidate ∧ rowsCheck rows candidate = true := by
          constructor
          · intro hold
            rcases point with ⟨a,b,c⟩
            have same := TwistEquation.intersectionOfRows_eq rows candidate a b c found hold
            refine ⟨same.symm, ?_⟩
            rw [same]
            exact (rowsCheck_iff _ _).mpr hold
          · rintro ⟨rfl, check⟩
            exact (rowsCheck_iff _ _).mp check
        have rest := ih more
        simp only [fullRankPoints, found, more, Option.some.injEq] at finished
        rw [← finished, exists_mem_cons, thisSystem, ← rest]
        by_cases check : rowsCheck rows candidate = true <;> simp [check]

def parityMatches (a b c : Int) (point : TwistPoint) : Bool :=
  point.1%2 == a%2 && point.2.1%2 == b%2 && point.2.2%2 == c%2

/-- Return the unit-Jones triples in the indicated parity class, provided
the systems can all be resolved by three independent rows. The
normalization writhe can be any affine expression in the net twists. -/
def TripleTwistClasp.unitTriplesInParityWithWrithe? (clasp : TripleTwistClasp) (a b c : Int) (writhe : TwistEquation) :
    Option (List (Int × Int × Int)) :=
  let systems := clasp.unitShiftSystemsWithWrithe a b c writhe
  (fullRankPoints (systems.map fun rows => rows.map (claspEquationRowWithWrithe writhe))).map
    (List.filter (parityMatches a b c))

theorem TripleTwistClasp.unit_iff_mem_unitTriplesInParityWithWrithe (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : TwistEquation) (a b c : Int) (points : List (Int × Int × Int))
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2)
    (finished : clasp.unitTriplesInParityWithWrithe? a b c writhe = some points) :
    coefficient (clasp.normalized left middle right
      (writhe.value (twistWrithe left) (twistWrithe middle) (twistWrithe right))) = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  let systems := clasp.unitShiftSystemsWithWrithe a b c writhe
  let target := (twistWrithe left,twistWrithe middle,twistWrithe right)
  cases all : fullRankPoints (systems.map fun rows => rows.map (claspEquationRowWithWrithe writhe)) with
  | none => simp [TripleTwistClasp.unitTriplesInParityWithWrithe?, systems, all] at finished
  | some raw =>
    have parity : parityMatches a b c target = true := by simp [parityMatches,target,ha,hb,hc]
    change Option.map (List.filter (parityMatches a b c)) _ = some points at finished
    rw [all] at finished
    have eq : raw.filter (parityMatches a b c) = points := Option.some.inj finished
    change _ ↔ target ∈ points
    simp only [← eq, List.mem_filter, parity, and_true, fullRankPoints_spec all]
    have unit := clasp.unit_iff_unitShiftSystemsWithWrithe left middle right writhe a b c ha hb hc
    dsimp only at unit
    rw [unit]
    simp only [List.mem_map, TwistEquation.holdsAt]
    constructor
    · rintro ⟨eqs, mem, holds⟩
      refine ⟨_, ⟨eqs,mem,rfl⟩, ?_⟩
      intro row rowMem
      obtain ⟨eq,member,rfl⟩ := List.mem_map.mp rowMem
      exact (claspEquationRowWithWrithe_iff _ _ _ _ _).mpr (holds eq member)
    · rintro ⟨rows, ⟨eqs,mem,rfl⟩, holds⟩
      exact ⟨eqs, mem, fun eq member => (claspEquationRowWithWrithe_iff _ _ _ _ _).mp
        (holds _ (List.mem_map_of_mem member))⟩

private theorem mem_unitTriplesInParityWithWrithe_parity (clasp : TripleTwistClasp)
    (writhe : TwistEquation) (a b c : Int) (points : List TwistPoint) (u v t : Int)
    (finished : clasp.unitTriplesInParityWithWrithe? a b c writhe = some points)
    (member : (u,v,t) ∈ points) : u%2 = a%2 ∧ v%2 = b%2 ∧ t%2 = c%2 := by
  unfold TripleTwistClasp.unitTriplesInParityWithWrithe? at finished
  dsimp only at finished
  cases h : fullRankPoints ((clasp.unitShiftSystemsWithWrithe a b c writhe).map
      (fun rows => rows.map (claspEquationRowWithWrithe writhe))) with
  | none => rw [h] at finished; contradiction
  | some raw =>
    rw [h] at finished
    rw [← Option.some.inj finished] at member
    have same := (List.mem_filter.mp member).2
    simpa only [parityMatches, Bool.and_eq_true, beq_iff_eq, and_assoc] using same

/-- Solve one parity class with constant normalization writhe. -/
def TripleTwistClasp.unitTriplesInParity? (clasp : TripleTwistClasp) (a b c writhe : Int) :
    Option (List (Int × Int × Int)) :=
  clasp.unitTriplesInParityWithWrithe? a b c (.ofConstant writhe)

theorem TripleTwistClasp.unit_iff_mem_unitTriplesInParity (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe a b c : Int) (points : List (Int × Int × Int))
    (ha : twistWrithe left % 2 = a%2) (hb : twistWrithe middle % 2 = b%2)
    (hc : twistWrithe right % 2 = c%2)
    (finished : clasp.unitTriplesInParity? a b c writhe = some points) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  simpa using
    clasp.unit_iff_mem_unitTriplesInParityWithWrithe left middle right (.ofConstant writhe) a b c points
      ha hb hc finished

/-- Combine lists of points when every member has a finite result. -/
def collectPoints {α : Type} (f : α → Option (List TwistPoint)) :
    List α → Option (List TwistPoint)
  | [] => some []
  | first :: rest =>
    match f first, collectPoints f rest with
    | some pts, some tail => some (pts ++ tail)
    | _, _ => none

theorem collectPoints_spec {α : Type} (f : α → Option (List TwistPoint))
    {classes : List α} {points : List TwistPoint} (finished : collectPoints f classes = some points)
    (point : TwistPoint) :
    point ∈ points ↔ ∃ cls ∈ classes, ∃ pts, f cls = some pts ∧ point ∈ pts := by
  induction classes generalizing points with
  | nil => simp_all [collectPoints]
  | cons cls rest ih =>
    cases current : f cls with
    | none => simp [collectPoints,current] at finished
    | some pts =>
      cases more : collectPoints f rest with
      | none => simp [collectPoints,current,more] at finished
      | some tail =>
        simp only [collectPoints,current,more,Option.some.injEq] at finished
        rw [← finished, List.mem_append, exists_mem_cons, ← ih more]
        simp [current]

theorem collectPoints_has_points {α : Type} (f : α → Option (List TwistPoint))
    {classes : List α} {points : List TwistPoint} (finished : collectPoints f classes = some points)
    (cls : α) (member : cls ∈ classes) : ∃ pts, f cls = some pts := by
  induction classes generalizing points with
  | nil => simp at member
  | cons first rest ih =>
    cases head : f first with
    | none => simp [collectPoints,head] at finished
    | some pts =>
      cases tail : collectPoints f rest with
      | none => simp [collectPoints,head,tail] at finished
      | some remaining =>
        rcases List.mem_cons.mp member with rfl | in_rest
        · exact ⟨pts,head⟩
        · exact ih tail in_rest

def parityClasses : List (Int × Int × Int) :=
  [(0,0,0), (0,0,1), (0,1,0), (0,1,1), (1,0,0), (1,0,1), (1,1,0), (1,1,1)]

theorem parityClass_mem (a b c : Int) : (a%2,b%2,c%2) ∈ parityClasses := by
  have ha : a%2 = 0 ∨ a%2 = 1 := by omega
  have hb : b%2 = 0 ∨ b%2 = 1 := by omega
  have hc : c%2 = 0 ∨ c%2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp [parityClasses, ha, hb, hc]

private theorem parityClass_canonical (p : TwistPoint) (member : p ∈ parityClasses) :
    (p.1%2,p.2.1%2,p.2.2%2) = p := by
  have check : parityClasses.all (fun (a,b,c) => (a%2,b%2,c%2) == (a,b,c)) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp check p member)

/-- Solve all parity classes with the specified affine writhe in each class.
A missing writhe omits that class. A surviving system of deficient rank
returns none for the whole call. -/
def TripleTwistClasp.unitTriplesWithWrithe? (clasp : TripleTwistClasp)
    (classWrithe : TwistPoint → Option TwistEquation) : Option (List TwistPoint) :=
  collectPoints (fun p => match classWrithe p with
    | none => some []
    | some w => clasp.unitTriplesInParityWithWrithe? p.1 p.2.1 p.2.2 w) parityClasses

theorem TripleTwistClasp.unit_iff_mem_unitTriplesWithWrithe (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : TwistEquation) (classWrithe : TwistPoint → Option TwistEquation)
    (points : List TwistPoint)
    (selected : classWrithe (twistWrithe left % 2,twistWrithe middle % 2,twistWrithe right % 2) = some writhe)
    (finished : clasp.unitTriplesWithWrithe? classWrithe = some points) :
    coefficient (clasp.normalized left middle right
      (writhe.value (twistWrithe left) (twistWrithe middle) (twistWrithe right))) = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  let a := twistWrithe left
  let b := twistWrithe middle
  let c := twistWrithe right
  let p := (a%2,b%2,c%2)
  let classify (q : TwistPoint) :=
    match classWrithe q with
    | none => some []
    | some w => clasp.unitTriplesInParityWithWrithe? q.1 q.2.1 q.2.2 w
  have complete : collectPoints classify parityClasses = some points := finished
  have inClasses : p ∈ parityClasses := parityClass_mem a b c
  have classAt : classify p = clasp.unitTriplesInParityWithWrithe? (a%2) (b%2) (c%2) writhe := by
    change classWrithe p = some writhe at selected
    simp [classify, selected, p]
  change _ ↔ (a,b,c) ∈ points
  constructor
  · intro unit
    obtain ⟨classPoints, found⟩ := collectPoints_has_points classify complete p inClasses
    have foundInParity := found
    rw [classAt] at foundInParity
    have ha : twistWrithe left % 2 = (a%2)%2 := by simp [a]
    have hb : twistWrithe middle % 2 = (b%2)%2 := by simp [b]
    have hc : twistWrithe right % 2 = (c%2)%2 := by simp [c]
    exact (collectPoints_spec classify complete (a,b,c)).mpr
      ⟨p, inClasses, classPoints, found,
        (clasp.unit_iff_mem_unitTriplesInParityWithWrithe left middle right writhe _ _ _ _ ha hb hc foundInParity).mp unit⟩
  · intro member
    obtain ⟨q, hq, pts, found, mem⟩ := (collectPoints_spec classify complete (a,b,c)).mp member
    cases h : classWrithe q with
    | none =>
      have empty : some [] = some pts := by simpa only [classify,h] using found
      rw [← Option.some.inj empty] at mem
      contradiction
    | some w =>
      have foundInParity : clasp.unitTriplesInParityWithWrithe? q.1 q.2.1 q.2.2 w = some pts := by
        simpa only [classify,h] using found
      obtain ⟨ha,hb,hc⟩ := mem_unitTriplesInParityWithWrithe_parity clasp w _ _ _ _ a b c foundInParity mem
      have classEq : p = q := by
        change (a%2,b%2,c%2) = q
        rw [ha,hb,hc,parityClass_canonical q hq]
      have writheEq : w = writhe := by
        apply Option.some.inj
        rw [← h, ← classEq]
        exact selected
      subst w
      exact (clasp.unit_iff_mem_unitTriplesInParityWithWrithe left middle right writhe _ _ _ _ ha hb hc foundInParity).mpr mem

/-- Search all parity classes at the chosen writhe. Return none if
one of the surviving systems lacks three independent rows. -/
def TripleTwistClasp.unitTriples? (clasp : TripleTwistClasp) (writhe : Int) :
    Option (List (Int × Int × Int)) :=
  clasp.unitTriplesWithWrithe? (fun _ => some (.ofConstant writhe))

theorem TripleTwistClasp.unit_iff_mem_unitTriples (clasp : TripleTwistClasp)
    (left middle right : List Sign) (writhe : Int) (points : List (Int × Int × Int))
    (finished : clasp.unitTriples? writhe = some points) :
    coefficient (clasp.normalized left middle right writhe) = oneCoefficient ↔
      (twistWrithe left,twistWrithe middle,twistWrithe right) ∈ points := by
  simpa using
    clasp.unit_iff_mem_unitTriplesWithWrithe left middle right (.ofConstant writhe) _ points rfl finished

end Jones.EKT
