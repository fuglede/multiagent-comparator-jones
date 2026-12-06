import Proofs.KhovanovPackedCochain
import Proofs.KhovanovStatesAtDegree
import Proofs.KhovanovFilteredPivot

/-! Verify a nonzero ordinary homology class from a cycle and a separating functional. -/

namespace Jones.Khovanov.Reduction

open Pivot ConcreteCube PackedCochain PackedColumnSpan Linearization

variable {n : Nat}

/-- Enumerate the enhanced states in one bidegree, filtering after the
homological height enumeration. -/
def bidegreeStates (word : BraidWord n) (degree : Int × Int) : List (State word) :=
  (statesAtDegree word degree.1).filter (fun s => s.bidegree.2 == degree.2)

theorem mem_bidegreeStates {word : BraidWord n} (s : State word) (degree : Int × Int) :
    s ∈ bidegreeStates word degree ↔ s.bidegree = degree := by
  simp only [bidegreeStates, List.mem_filter, mem_statesAtDegree, beq_iff_eq, Prod.ext_iff]

theorem bidegreeStates_nodup (word : BraidWord n) (degree : Int × Int) :
    (bidegreeStates word degree).Nodup :=
  (statesAtDegree_nodup word degree.1).filter _

/-- Each selected index adds its state to the cochain modulo two.
Indices outside the row list contribute zero. -/
private def chosenStates {word : BraidWord n} (rows : List (State word))
    (indices : List Nat) : List (State word) :=
  indices.filterMap (fun j => rows[j]?)

private theorem mem_chosenStates {word : BraidWord n} {rows : List (State word)} {indices : List Nat}
    {s : State word} (member : s ∈ chosenStates rows indices) : s ∈ rows := by
  obtain ⟨j, _, atIndex⟩ := List.mem_filterMap.mp member
  obtain ⟨valid, equal⟩ := List.getElem?_eq_some_iff.mp atIndex
  exact equal ▸ List.getElem_mem valid

/-- Pack the ordinary column by visiting its actual outputs. -/
private def ordinaryColumn {word : BraidWord n} (rows : List (State word)) (s : State word) :
    BitVec rows.length :=
  packedOutputs rows (LinearizedCube.differential word s)

private theorem ordinaryColumn_eq {word : BraidWord n} (rows : List (State word))
    (nd : rows.Nodup) (s : State word) :
    ordinaryColumn rows s = pack rows ((LinearizedCube.complex word).d (basis s)) := by
  rw [ordinaryColumn, packedOutputs_eq _ nd]
  congr 1
  funext t
  exact (LinearizedCube.basis_coefficient word s t).symm

private def outgoingImage {word : BraidWord n} (rows chosen : List (State word)) :
    BitVec rows.length :=
  chosen.foldr (fun s rest => ordinaryColumn rows s ^^^ rest) 0

private theorem outgoingImage_eq {word : BraidWord n} (rows chosen : List (State word))
    (nd : rows.Nodup) :
    outgoingImage rows chosen = pack rows ((LinearizedCube.complex word).d (coefficient chosen)) := by
  let d := LinearizedCube.complex word
  induction chosen with
  | nil => exact ((congrArg (pack rows) d.map_zero).trans (pack_zero rows)).symm
  | cons s rest ih =>
    have step : coefficient (s :: rest) = add (basis s) (coefficient rest) := by
      funext t
      have bit : (s == t) = decide (s = t) := by
        apply Bool.eq_iff_iff.mpr
        simp
      simp [coefficient, add, basis, bit]
    change (ordinaryColumn rows s ^^^ outgoingImage rows rest) = pack rows (d.d (coefficient (s :: rest)))
    rw [step, d.map_add, pack_add, ordinaryColumn_eq _ nd, ih]

private theorem coefficient_supported {word : BraidWord n} {degree : Int × Int}
    (chosen : List (State word)) (support : ∀ t ∈ chosen, t.bidegree = degree) :
    supportedIn State.bidegree degree (coefficient chosen) := by
  intro t outside
  unfold coefficient
  rw [← sum_false chosen]
  apply sum_congr
  intro s member
  exact beq_eq_false_iff_ne.mpr (fun equal => outside (equal ▸ support s member))

private theorem basis_supported {word : BraidWord n} (s : State word) :
    supportedIn State.bidegree s.bidegree (basis s) := by
  intro t outside
  have different : s ≠ t := fun equal => outside (congrArg State.bidegree equal.symm)
  simp [basis, different]

private theorem ordinary_boundary_projection {word : BraidWord n} (degree : Int × Int)
    (target : BitVec (bidegreeStates word degree).length) :
    InSpan ((bidegreeStates word (degree.1-1, degree.2)).map (ordinaryColumn (bidegreeStates word degree))) target ↔
      ∃ v, pack (bidegreeStates word degree) ((LinearizedCube.complex word).d v) = target := by
  let rows := bidegreeStates word degree
  let sources := bidegreeStates word (degree.1-1, degree.2)
  have exactColumns : sources.map (ordinaryColumn rows) = projectedColumns (LinearizedCube.complex word) rows sources := by
    unfold projectedColumns
    exact List.map_congr_left (fun s _ => ordinaryColumn_eq rows (bidegreeStates_nodup word degree) s)
  change InSpan (sources.map (ordinaryColumn rows)) target ↔ ∃ v, pack rows ((LinearizedCube.complex word).d v) = target
  rw [exactColumns]
  apply projected_boundaries _ (states word) rows sources (states_nodup word) mem_states
  intro s omitted
  rw [← pack_zero]
  apply (pack_eq_iff _ _ _).mpr
  intro t member
  have atDegree := (mem_bidegreeStates t degree).mp member
  apply LinearizedCube.complex_bidegree (basis_supported s) t
  intro next
  apply omitted
  apply (mem_bidegreeStates s _).mpr
  have hom := congrArg Prod.fst (atDegree.symm.trans next)
  have quantum := congrArg Prod.snd (atDegree.symm.trans next)
  exact Prod.ext (by dsimp at hom; omega) quantum.symm

/-- Interpret a list of row indices as a cochain in the specified bidegree. -/
def degreeCochain (b : Braid) (degree : Int × Int) (indices : List Nat) : Pivot.Vector (State b.word) :=
  coefficient (chosenStates (bidegreeStates b.word degree) indices)

private theorem degreeCochain_supported (b : Braid) (degree : Int × Int) (indices : List Nat) :
    supportedIn State.bidegree degree (degreeCochain b degree indices) :=
  coefficient_supported _ (fun t member => (mem_bidegreeStates t degree).mp (mem_chosenStates member))

private def degreeMask (b : Braid) (degree : Int × Int) (indices : List Nat) :
    BitVec (bidegreeStates b.word degree).length :=
  packedOutputs (bidegreeStates b.word degree) (chosenStates (bidegreeStates b.word degree) indices)

private theorem degreeMask_eq (b : Braid) (degree : Int × Int) (indices : List Nat) :
    degreeMask b degree indices = pack (bidegreeStates b.word degree) (degreeCochain b degree indices) :=
  packedOutputs_eq _ (bidegreeStates_nodup _ _) _

private def degreeCycleClosed (b : Braid) (degree : Int × Int) (indices : List Nat) : Bool :=
  let chosen := chosenStates (bidegreeStates b.word degree) indices
  let above := bidegreeStates b.word (degree.1+1, degree.2)
  outgoingImage above chosen == 0

private theorem degreeCycleClosed_correct (b : Braid) (degree : Int × Int) (indices : List Nat) :
    degreeCycleClosed b degree indices = true ↔
      (LinearizedCube.complex b.word).d (degreeCochain b degree indices) = zero := by
  let above := bidegreeStates b.word (degree.1+1, degree.2)
  let chosen := chosenStates (bidegreeStates b.word degree) indices
  let image := (LinearizedCube.complex b.word).d (degreeCochain b degree indices)
  change (outgoingImage above chosen == 0) = true ↔ image = zero
  rw [beq_iff_eq, outgoingImage_eq above chosen (bidegreeStates_nodup _ _), ← pack_zero above]
  constructor
  · intro packedZero
    funext t
    by_cases inGrade : t.bidegree = (degree.1+1, degree.2)
    · exact (pack_eq_iff _ _ _).mp packedZero t ((mem_bidegreeStates t _).mpr inGrade)
    · exact LinearizedCube.complex_bidegree (degreeCochain_supported b degree indices) t inGrade
  · exact congrArg (pack above)

private def incomingColumns (b : Braid) (degree : Int × Int) :
    List (BitVec (bidegreeStates b.word degree).length) :=
  (bidegreeStates b.word (degree.1-1, degree.2)).map (ordinaryColumn (bidegreeStates b.word degree))

private theorem incomingColumns_span_iff (b : Braid) (degree : Int × Int) {v : Pivot.Vector (State b.word)}
    (graded : supportedIn State.bidegree degree v) :
    InSpan (incomingColumns b degree) (pack (bidegreeStates b.word degree) v) ↔
      ∃ w, (LinearizedCube.complex b.word).d w = v := by
  let rows := bidegreeStates b.word degree
  let d := LinearizedCube.complex b.word
  constructor
  · have gradedLift {target : BitVec rows.length} (span : InSpan (incomingColumns b degree) target) :
        ∃ w, supportedIn State.bidegree (degree.1-1, degree.2) w ∧ pack rows (d.d w) = target := by
      induction span with
      | zero => exact ⟨zero, fun _ _ => rfl, by rw [d.map_zero, pack_zero]⟩
      | add member _ ih =>
        obtain ⟨s, selected, rfl⟩ := List.mem_map.mp member
        obtain ⟨w, supported, packed⟩ := ih
        have sDegree := (mem_bidegreeStates s _).mp selected
        have sSupported := sDegree ▸ basis_supported s
        refine ⟨add (basis s) w, sSupported.add supported, ?_⟩
        rw [d.map_add, pack_add, ← ordinaryColumn_eq rows (bidegreeStates_nodup _ _), packed]
    intro span
    obtain ⟨w, supported, packed⟩ := gradedLift span
    refine ⟨w, funext fun t => ?_⟩
    by_cases inGrade : t.bidegree = degree
    · exact (pack_eq_iff _ _ _).mp packed t ((mem_bidegreeStates t _).mpr inGrade)
    · have image := LinearizedCube.complex_bidegree supported t
      have shifted : ((degree.1-1)+1, degree.2) = degree := Prod.ext (by omega) rfl
      rw [shifted] at image
      exact (image inGrade).trans (graded t inGrade).symm
  · rintro ⟨w, boundary⟩
    exact (ordinary_boundary_projection degree _).mpr ⟨w, congrArg (pack rows) boundary⟩

/-- Verify the cycle and the boundary obstruction using the three
adjacent homological degrees at one quantum degree. -/
def checkDegreeCycle (b : Braid) (degree : Int × Int) (indices : List Nat) (dual : Nat) : Bool :=
  degreeCycleClosed b degree indices &&
    checkObstruction (incomingColumns b degree) (degreeMask b degree indices)
      (BitVec.ofNat (bidegreeStates b.word degree).length dual)

/-- Find a separating mask for a supplied cycle by eliminating the incoming columns. -/
def findDegreeCycleObstruction (b : Braid) (degree : Int × Int) (indices : List Nat) : Option Nat :=
  if degreeCycleClosed b degree indices then
    (findObstruction (incomingColumns b degree) (degreeMask b degree indices)).map BitVec.toNat
  else none

theorem findDegreeCycleObstruction_verified (b : Braid) (degree : Int × Int) (indices : List Nat)
    {dual : Nat} (found : findDegreeCycleObstruction b degree indices = some dual) :
    checkDegreeCycle b degree indices dual = true := by
  unfold findDegreeCycleObstruction at found
  split at found
  next closed =>
    obtain ⟨mask, certificate, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [checkDegreeCycle, closed, Bool.true_and, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact (checkObstruction_correct _ _ _).mpr (findObstruction_sound certificate)
  next => cases found

theorem findDegreeCycleObstruction_isSome (b : Braid) (degree : Int × Int) (indices : List Nat) :
    (findDegreeCycleObstruction b degree indices).isSome = true ↔
      ∃ dual, checkDegreeCycle b degree indices dual = true := by
  constructor
  · intro found
    cases result : findDegreeCycleObstruction b degree indices with
    | none => simp [result] at found
    | some dual => exact ⟨dual, findDegreeCycleObstruction_verified b degree indices result⟩
  · rintro ⟨dual, accepted⟩
    obtain ⟨closed, obstruction⟩ := Bool.and_eq_true_iff.mp accepted
    have outside := not_inSpan_of_separates ((checkObstruction_correct _ _ _).mp obstruction)
    have absent : contains (incomingColumns b degree) (degreeMask b degree indices) = false :=
      Bool.eq_false_iff.mpr (fun hit => outside ((contains_correct _ _).mp hit))
    simp [findDegreeCycleObstruction, closed, findObstruction_isSome, absent]

private theorem checkedCycle_properties (b : Braid) (degree : Int × Int) (indices : List Nat) (dual : Nat)
    (accepted : checkDegreeCycle b degree indices dual = true) :
    (LinearizedCube.complex b.word).d (degreeCochain b degree indices) = zero ∧
      supportedIn State.bidegree degree (degreeCochain b degree indices) ∧
      ¬ ∃ v, (LinearizedCube.complex b.word).d v = degreeCochain b degree indices := by
  obtain ⟨vanishes, separates⟩ := Bool.and_eq_true_iff.mp accepted
  have graded := degreeCochain_supported b degree indices
  have blocked := not_inSpan_of_separates ((checkObstruction_correct _ _ _).mp separates)
  rw [degreeMask_eq, incomingColumns_span_iff b degree graded] at blocked
  exact ⟨(degreeCycleClosed_correct b degree indices).mp vanishes, graded, blocked⟩

/-- The finder succeeds exactly for supplied cycles which are not boundaries. -/
theorem findDegreeCycleObstruction_correct (b : Braid) (degree : Int × Int) (indices : List Nat) :
    (findDegreeCycleObstruction b degree indices).isSome = true ↔
      (LinearizedCube.complex b.word).d (degreeCochain b degree indices) = zero ∧
      ¬ ∃ w, (LinearizedCube.complex b.word).d w = degreeCochain b degree indices := by
  constructor
  · intro found
    obtain ⟨dual, accepted⟩ := (findDegreeCycleObstruction_isSome b degree indices).mp found
    obtain ⟨closed, _, notBoundary⟩ := checkedCycle_properties b degree indices dual accepted
    exact ⟨closed, notBoundary⟩
  · rintro ⟨cycle, notBoundary⟩
    have closed := (degreeCycleClosed_correct b degree indices).mpr cycle
    have graded := degreeCochain_supported b degree indices
    have absent : contains (incomingColumns b degree) (degreeMask b degree indices) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      have span := (contains_correct _ _).mp hit
      rw [degreeMask_eq, incomingColumns_span_iff b degree graded] at span
      exact notBoundary span
    simp [findDegreeCycleObstruction, closed, findObstruction_isSome, absent]

theorem checkDegreeCycle_sound (b : Braid) (degree : Int × Int) (indices : List Nat) (dual : Nat)
    (accepted : checkDegreeCycle b degree indices dual = true) :
    ∃ (cycle : (LinearizedCube.complex b.word).Cycle), supportedIn State.bidegree degree cycle.val ∧
      ¬ ∃ v, (LinearizedCube.complex b.word).d v = cycle.val := by
  obtain ⟨closed, support, notBoundary⟩ := checkedCycle_properties b degree indices dual accepted
  exact ⟨⟨degreeCochain b degree indices, closed⟩, support, notBoundary⟩

private theorem NormalForm.zeroClass_coordinates {input : FiniteComplex} (r : NormalForm input) :
    r.homologyCoordinates input.differential.zeroClass = zero := by
  have zeroAdd : input.differential.addClasses input.differential.zeroClass input.differential.zeroClass =
      input.differential.zeroClass := by
    exact congrArg (Quotient.mk _) (Subtype.ext (add_self zero))
  have coordinates := r.homologyCoordinates_add input.differential.zeroClass input.differential.zeroClass
  rwa [zeroAdd, add_self] at coordinates

/-- A non-boundary cycle in one bidegree forces that bidegree to appear
in the certified ordinary homology table. -/
theorem bidegree_mem_of_cycle (b : Braid) (degree : Int × Int) (z : (LinearizedCube.complex b.word).Cycle)
    (support : supportedIn State.bidegree degree z.val) (notBoundary : ¬ ∃ v, (LinearizedCube.complex b.word).d v = z.val) :
    degree ∈ homologyDegrees b := by
  let r := braidNormalForm b
  let c := ofBraid b
  let h : c.differential.Homology := Quotient.mk c.differential.homologySetoid z
  have graded : supportedIn r.terminal.degree degree (r.homologyCoordinates h) :=
    (r.homologyCoordinates_degree (q := degree)).mpr ⟨z, rfl, support⟩
  apply Classical.byContradiction
  intro absent
  have allZero : r.homologyCoordinates h = zero := by
    funext t
    apply graded
    intro same
    exact absent (List.mem_map.mpr ⟨t, r.terminal.complete t, same⟩)
  have equal : h = c.differential.zeroClass := by
    calc
      _ = r.classOfCoordinates (r.homologyCoordinates h) := (r.classOfCoordinates_homologyCoordinates h).symm
      _ = r.classOfCoordinates (r.homologyCoordinates c.differential.zeroClass) := by rw [allZero, r.zeroClass_coordinates]
      _ = _ := r.classOfCoordinates_homologyCoordinates _
  obtain ⟨v, boundary⟩ := Quotient.exact equal
  apply notBoundary
  refine ⟨v, ?_⟩
  change (LinearizedCube.complex b.word).d v = add z.val zero at boundary
  simpa only [add_zero] using boundary

/-- The verified cycle and dual mask exhibit an ordinary homology bidegree. -/
theorem checkDegreeCycle_mem (b : Braid) (degree : Int × Int) (indices : List Nat) (dual : Nat)
    (accepted : checkDegreeCycle b degree indices dual = true) : degree ∈ homologyDegrees b := by
  obtain ⟨z, support, notBoundary⟩ := checkDegreeCycle_sound b degree indices dual accepted
  exact bidegree_mem_of_cycle b degree z support notBoundary

/-- Check two independent classes in the same bidegree. The first dual
mask also vanishes on the second cycle. -/
def checkDegreeCyclePair (b : Braid) (degree : Int × Int)
    (first second : List Nat) (firstDual secondDual : Nat) : Bool :=
  checkDegreeCycle b degree first firstDual && checkDegreeCycle b degree second secondDual &&
    !PackedColumnSpan.dot (BitVec.ofNat (bidegreeStates b.word degree).length firstDual) (degreeMask b degree second)

private theorem class_ne_zero {α : Type} (d : Complex α) (z : d.Cycle)
    (notBoundary : ¬ ∃ v, d.d v = z.val) : Quotient.mk d.homologySetoid z ≠ d.zeroClass := by
  intro same
  obtain ⟨v, boundary⟩ := Quotient.exact same
  apply notBoundary
  refine ⟨v, ?_⟩
  change d.d v = add z.val zero at boundary
  simpa only [add_zero] using boundary

private theorem NormalForm.two_classes {input : FiniteComplex} (r : NormalForm input)
    (u v : input.differential.Homology)
    (uNonzero : u ≠ input.differential.zeroClass) (vNonzero : v ≠ input.differential.zeroClass)
    (distinct : u ≠ v) : 2 ≤ r.terminal.degreeTable.length := by
  have injective : Function.Injective r.homologyCoordinates := fun _ _ eq => by
    simpa only [r.classOfCoordinates_homologyCoordinates] using congrArg r.classOfCoordinates eq
  have nonzero (x : input.differential.Homology) (hx : x ≠ input.differential.zeroClass) :
      r.homologyCoordinates x ≠ zero := by
    intro eq
    exact hx (injective (eq.trans r.zeroClass_coordinates.symm))
  rw [FiniteComplex.degreeTable, List.length_map]
  cases casesNodes : r.terminal.nodes with
  | nil =>
    exfalso
    apply nonzero u uNonzero
    funext a
    have member := r.terminal.complete a
    rw [casesNodes] at member
    exact False.elim (List.not_mem_nil member)
  | cons a rest =>
    cases rest with
    | nil =>
      have unique (s : r.terminal.Index) : s = a := by
        have member := r.terminal.complete s
        simpa only [casesNodes, List.mem_singleton] using member
      have active (x : input.differential.Homology) (hx : x ≠ input.differential.zeroClass) :
          r.homologyCoordinates x a = true := by
        cases on : r.homologyCoordinates x a
        · exfalso
          apply nonzero x hx
          funext s
          rw [unique s]
          exact on
        · rfl
      exfalso
      apply distinct
      apply injective
      funext s
      rw [unique s, active u uNonzero, active v vNonzero]
    | cons b tail => simp

theorem checkDegreeCyclePair_rank (b : Braid) (degree : Int × Int)
    (first second : List Nat) (firstDual secondDual : Nat)
    (accepted : checkDegreeCyclePair b degree first second firstDual secondDual = true) :
    2 ≤ (homologyDegrees b).length := by
  unfold checkDegreeCyclePair at accepted
  obtain ⟨both, other⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨firstOk, secondOk⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨firstClosed, _, firstNonzero⟩ := checkedCycle_properties b degree first firstDual firstOk
  obtain ⟨secondClosed, _, secondNonzero⟩ := checkedCycle_properties b degree second secondDual secondOk
  let c := ofBraid b
  let u : c.differential.Cycle := ⟨degreeCochain b degree first, firstClosed⟩
  let v : c.differential.Cycle := ⟨degreeCochain b degree second, secondClosed⟩
  let rows := bidegreeStates b.word degree
  let sources := bidegreeStates b.word (degree.1-1, degree.2)
  let mask := BitVec.ofNat rows.length firstDual
  have firstSeparates : Separates (sources.map (ordinaryColumn rows)) (degreeMask b degree first) mask := by
    have checks := (Bool.and_eq_true_iff.mp firstOk).2
    exact (checkObstruction_correct _ _ _).mp checks
  have rejectsSecond : PackedColumnSpan.dot mask (degreeMask b degree second) = false := by
    simpa only [Bool.not_eq_true'] using other
  have distinction : Quotient.mk c.differential.homologySetoid u ≠ Quotient.mk _ v := by
    intro same
    obtain ⟨w, boundary⟩ := Quotient.exact same
    let target := pack rows (add u.val v.val)
    have hit : PackedColumnSpan.dot mask target = true := by
      change PackedColumnSpan.dot mask (pack rows (add u.val v.val)) = true
      rw [pack_add, PackedColumnSpan.dot_xor]
      change (PackedColumnSpan.dot mask (pack rows (degreeCochain b degree first)) ^^
        PackedColumnSpan.dot mask (pack rows (degreeCochain b degree second))) = true
      rw [← degreeMask_eq b degree first, ← degreeMask_eq b degree second, firstSeparates.1,
        rejectsSecond]
      rfl
    have span : InSpan (sources.map (ordinaryColumn rows)) target :=
      (ordinary_boundary_projection degree target).mpr ⟨w, congrArg (pack rows) boundary⟩
    exact not_inSpan_of_separates ⟨hit, firstSeparates.2⟩ span
  exact (braidNormalForm b).two_classes _ _ (class_ne_zero c.differential u firstNonzero)
    (class_ne_zero c.differential v secondNonzero) distinction

end Jones.Khovanov.Reduction
