import Proofs.KhovanovPackedCochain
import Proofs.KhovanovStatesAtDegree
import Proofs.KhovanovFilteredPivot
import Proofs.KhovanovFirstBarNatanDifferential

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

private theorem chosenStates_nodup {word : BraidWord n} (rows : List (State word)) (indices : List Nat)
    (rowDistinct : rows.Nodup) (indexDistinct : indices.Nodup) : (chosenStates rows indices).Nodup := by
  apply List.pairwise_filterMap.mpr
  apply indexDistinct.imp
  intro i j different s atI t atJ same
  obtain ⟨validI, rfl⟩ := List.getElem?_eq_some_iff.mp atI
  obtain ⟨validJ, rfl⟩ := List.getElem?_eq_some_iff.mp atJ
  apply different
  have index := congrArg rows.idxOf same
  rwa [rowDistinct.idxOf_getElem i validI, rowDistinct.idxOf_getElem j validJ] at index

private def maskIndices (v : BitVec width) : List Nat :=
  (List.range width).filter v.getLsbD

private theorem pack_chosenStates_maskIndices {word : BraidWord n} (rows : List (State word))
    (nd : rows.Nodup) (mask : BitVec rows.length) :
    pack rows (coefficient (chosenStates rows (maskIndices mask))) = mask := by
  apply BitVec.eq_of_getLsbD_eq
  intro j valid
  rw [pack_bit _ _ valid, coefficient_count,
    (chosenStates_nodup rows (maskIndices mask) nd (List.nodup_range.filter _)).count]
  have selected : rows[j] ∈ chosenStates rows (maskIndices mask) ↔ mask.getLsbD j = true := by
    constructor
    · intro present
      obtain ⟨i, member, atI⟩ := List.mem_filterMap.mp present
      obtain ⟨validI, same⟩ := List.getElem?_eq_some_iff.mp atI
      have index := congrArg rows.idxOf same
      rw [nd.idxOf_getElem i validI, nd.idxOf_getElem j valid] at index
      exact index ▸ (List.mem_filter.mp member).2
    · intro bit
      exact List.mem_filterMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr valid, bit⟩,
        List.getElem?_eq_some_iff.mpr ⟨valid, rfl⟩⟩
  cases bit : mask.getLsbD j <;> simp [selected, bit]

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

private theorem coefficient_cons_basis {word : BraidWord n} (s : State word) (rest : List (State word)) :
    coefficient (s :: rest) = add (basis s) (coefficient rest) := by
  funext t
  have bit : (s == t) = decide (s = t) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp [coefficient, add, basis, bit]

private theorem outgoingImage_eq {word : BraidWord n} (rows chosen : List (State word))
    (nd : rows.Nodup) :
    outgoingImage rows chosen = pack rows ((LinearizedCube.complex word).d (coefficient chosen)) := by
  let d := LinearizedCube.complex word
  induction chosen with
  | nil => exact ((congrArg (pack rows) d.map_zero).trans (pack_zero rows)).symm
  | cons s rest ih =>
    change (ordinaryColumn rows s ^^^ outgoingImage rows rest) = pack rows (d.d (coefficient (s :: rest)))
    rw [coefficient_cons_basis, d.map_add, pack_add, ordinaryColumn_eq _ nd, ih]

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

private def packedDifferentialGraph {word : BraidWord n} (rows above : List (State word)) :
    List (BitVec (rows.length + above.length)) :=
  rows.zipIdx.map fun (s, i) => BitVec.twoPow rows.length i ++ ordinaryColumn above s

private theorem mem_packedDifferentialGraph {word : BraidWord n} (rows above : List (State word))
    (nd : rows.Nodup) (entry : BitVec (rows.length + above.length)) :
    entry ∈ packedDifferentialGraph rows above ↔
      ∃ s ∈ rows, pack rows (basis s) ++ ordinaryColumn above s = entry := by
  constructor
  · intro present
    obtain ⟨⟨s, i⟩, selected, rfl⟩ := List.mem_map.mp present
    obtain ⟨valid, rfl⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp selected)
    exact ⟨rows[i], List.getElem_mem valid, by rw [pack_basis_index rows nd valid]⟩
  · rintro ⟨s, present, rfl⟩
    obtain ⟨i, valid, rfl⟩ := List.mem_iff_getElem.mp present
    rw [pack_basis_index rows nd valid]
    exact List.mem_map.mpr ⟨(rows[i], i), List.mk_mem_zipIdx_iff_getElem?.mpr
      (List.getElem?_eq_some_iff.mpr ⟨valid, rfl⟩), rfl⟩

private theorem coefficient_filter_supported {word : BraidWord n} (degree : Int × Int)
    (z : Pivot.Vector (State word)) (graded : supportedIn State.bidegree degree z) :
    coefficient ((bidegreeStates word degree).filter z) = z := by
  funext t
  let rows := bidegreeStates word degree
  have nd : (rows.filter z).Nodup := (bidegreeStates_nodup word degree).filter _
  rw [coefficient_count, nd.count]
  by_cases selected : t.bidegree = degree
  · have member : t ∈ rows := (mem_bidegreeStates t degree).mpr selected
    cases bit : z t <;> simp [List.mem_filter, member, bit]
  · have absent : t ∉ rows.filter z := fun h => selected
      ((mem_bidegreeStates t degree).mp (List.mem_filter.mp h).1)
    simp [absent, graded t selected]

private theorem packedDifferentialGraph_span {word : BraidWord n} (degree : Int × Int)
    (entry : BitVec ((bidegreeStates word degree).length + (bidegreeStates word (degree.1+1, degree.2)).length)) :
    InSpan (packedDifferentialGraph (bidegreeStates word degree) (bidegreeStates word (degree.1+1, degree.2))) entry ↔
      ∃ z, supportedIn State.bidegree degree z ∧
        pack (bidegreeStates word degree) z ++
          pack (bidegreeStates word (degree.1+1, degree.2)) ((LinearizedCube.complex word).d z) = entry := by
  let rows := bidegreeStates word degree
  let above := bidegreeStates word (degree.1+1, degree.2)
  let d := LinearizedCube.complex word
  let graph := packedDifferentialGraph rows above
  let encode : Pivot.Vector (State word) → BitVec (rows.length + above.length) :=
    fun z => pack rows z ++ pack above (d.d z)
  have zeroEncoded : encode zero = 0 := by simp [encode, d.map_zero, pack_zero]
  have addEncoded (u v : Pivot.Vector (State word)) : encode (add u v) = encode u ^^^ encode v := by
    simp [encode, d.map_add, pack_add]
  have column (s : State word) (selected : s ∈ rows) : encode (basis s) ∈ graph := by
    apply (mem_packedDifferentialGraph rows above (bidegreeStates_nodup _ _) _).mpr
    exact ⟨s, selected, by rw [ordinaryColumn_eq _ (bidegreeStates_nodup _ _)]⟩
  change InSpan graph entry ↔ ∃ z, supportedIn State.bidegree degree z ∧ encode z = entry
  constructor
  · intro span
    induction span with
    | zero => exact ⟨zero, fun _ _ => rfl, zeroEncoded⟩
    | add present _ ih =>
      obtain ⟨s, selected, rfl⟩ := (mem_packedDifferentialGraph rows above (bidegreeStates_nodup _ _) _).mp present
      obtain ⟨z, graded, rfl⟩ := ih
      have grade := (mem_bidegreeStates s degree).mp selected
      refine ⟨add (basis s) z, (grade ▸ basis_supported s).add graded, ?_⟩
      rw [ordinaryColumn_eq _ (bidegreeStates_nodup _ _), addEncoded]
  · rintro ⟨z, graded, rfl⟩
    have spanOfSelected (selected : List (State word)) (subset : selected ⊆ rows) :
        InSpan graph (encode (coefficient selected)) := by
      induction selected with
      | nil => simpa [show coefficient ([] : List (State word)) = zero from rfl, zeroEncoded] using
          (InSpan.zero (columns := graph))
      | cons s rest ih =>
        rw [coefficient_cons_basis, addEncoded]
        exact InSpan.add (column s (subset List.mem_cons_self))
          (ih (fun _ member => subset (List.mem_cons_of_mem _ member)))
    rw [← coefficient_filter_supported degree z graded]
    exact spanOfSelected (rows.filter z) (fun _ member => (List.mem_filter.mp member).1)

private theorem pack_outgoing_eq_zero {word : BraidWord n} (degree : Int × Int) {z : Pivot.Vector (State word)}
    (graded : supportedIn State.bidegree degree z) :
    pack (bidegreeStates word (degree.1+1, degree.2)) ((LinearizedCube.complex word).d z) = 0 ↔
      (LinearizedCube.complex word).d z = zero := by
  let above := bidegreeStates word (degree.1+1, degree.2)
  rw [← pack_zero above]
  constructor
  · intro packedZero
    funext t
    by_cases inGrade : t.bidegree = (degree.1+1, degree.2)
    · exact (pack_eq_iff _ _ _).mp packedZero t ((mem_bidegreeStates t _).mpr inGrade)
    · exact LinearizedCube.complex_bidegree graded t inGrade
  · exact congrArg (pack above)

private def degreeKernelGenerators {word : BraidWord n} (degree : Int × Int) :
    List (BitVec ((bidegreeStates word degree).length + (bidegreeStates word (degree.1+1, degree.2)).length)) :=
  let rows := bidegreeStates word degree
  let above := bidegreeStates word (degree.1+1, degree.2)
  zeroRowGenerators (List.range above.length) (packedDifferentialGraph rows above)

private theorem degreeKernelGenerators_span {word : BraidWord n} (degree : Int × Int)
    (entry : BitVec ((bidegreeStates word degree).length + (bidegreeStates word (degree.1+1, degree.2)).length)) :
    InSpan (degreeKernelGenerators degree) entry ↔
      ∃ z, supportedIn State.bidegree degree z ∧ (LinearizedCube.complex word).d z = zero ∧
        pack (bidegreeStates word degree) z ++ (0 : BitVec (bidegreeStates word (degree.1+1, degree.2)).length) = entry := by
  let rows := bidegreeStates word degree
  let above := bidegreeStates word (degree.1+1, degree.2)
  change InSpan (zeroRowGenerators (List.range above.length) (packedDifferentialGraph rows above)) entry ↔ _
  rw [zeroRowGenerators_correct, packedDifferentialGraph_span degree entry]
  constructor
  · rintro ⟨⟨z, graded, packed⟩, zeroRows⟩
    have packedZero : pack above ((LinearizedCube.complex word).d z) = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i valid
      have bit := zeroRows i (List.mem_range.mpr valid)
      rw [← packed, BitVec.getLsbD_append, ite_eq_left valid] at bit
      simpa using bit
    exact ⟨z, graded, (pack_outgoing_eq_zero degree graded).mp packedZero, packedZero ▸ packed⟩
  · rintro ⟨z, graded, closed, rfl⟩
    refine ⟨⟨z, graded, by rw [closed, pack_zero]⟩, ?_⟩
    intro i member
    rw [BitVec.getLsbD_append, ite_eq_left (List.mem_range.mp member)]
    exact BitVec.getLsbD_zero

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
  rw [beq_iff_eq, outgoingImage_eq above chosen (bidegreeStates_nodup _ _)]
  exact pack_outgoing_eq_zero degree (degreeCochain_supported b degree indices)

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

/-- A non-boundary cochain supported in one bidegree admits an additive
functional on that bidegree that detects it and kills all boundaries. -/
theorem exists_degree_boundary_evaluation (b : Braid) (degree : Int × Int) {v : Pivot.Vector (State b.word)}
    (supported : supportedIn State.bidegree degree v)
    (notBoundary : ¬ ∃ w, (LinearizedCube.complex b.word).d w = v) :
    ∃ evaluate : Pivot.Vector (State b.word) → Bool,
      (∀ u z, evaluate (add u z) = (evaluate u ^^ evaluate z)) ∧
      (∀ u, evaluate ((LinearizedCube.complex b.word).d u) = false) ∧
      (∀ t, t.bidegree ≠ degree → evaluate (basis t) = false) ∧
      evaluate v = true := by
  let rows := bidegreeStates b.word degree
  let columns := incomingColumns b degree
  have excluded : ¬ InSpan columns (pack rows v) :=
    fun h => notBoundary ((incomingColumns_span_iff b degree supported).mp h)
  have miss : contains columns (pack rows v) = false :=
    Bool.eq_false_iff.mpr (fun hit => excluded ((contains_correct _ _).mp hit))
  have found : (findObstruction columns (pack rows v)).isSome = true := by
    rw [findObstruction_isSome, miss]
    rfl
  cases h : findObstruction columns (pack rows v) with
  | none => simp [h] at found
  | some mask =>
    have certificate := findObstruction_sound h
    have cancels {target : BitVec rows.length} (span : InSpan columns target) :
        PackedColumnSpan.dot mask target = false := by
      induction span with
      | zero => exact PackedColumnSpan.dot_zero mask
      | add member _ ih => rw [dot_xor, certificate.2 _ member, ih]; rfl
    let evaluate (u : Pivot.Vector (State b.word)) := PackedColumnSpan.dot mask (pack rows u)
    refine ⟨evaluate, ?_, ?_, ?_, certificate.1⟩
    · intro u z
      simp only [evaluate, pack_add, dot_xor]
    · intro u
      exact cancels ((ordinary_boundary_projection degree _).mpr ⟨u,rfl⟩)
    · intro t off
      have packedZero : pack rows (basis t) = 0 := by
        rw [← pack_zero]
        exact (pack_eq_iff _ _ _).mpr fun s hs =>
          decide_eq_false (fun eq => off (eq ▸ (mem_bidegreeStates s _).mp hs))
      change PackedColumnSpan.dot mask (pack rows (basis t)) = false
      rw [packedZero]
      exact cancels InSpan.zero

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

/-- Find a nonzero ordinary homology class in one bidegree by eliminating the
outgoing rows while keeping the source coordinates, then testing the resulting
kernel generators against the incoming columns. -/
def findDegreeCycle (b : Braid) (degree : Int × Int) : Option (List Nat × Nat) :=
  let rows := bidegreeStates b.word degree
  let above := bidegreeStates b.word (degree.1+1, degree.2)
  let incoming := incomingColumns b degree
  let isBoundary := prepareContains incoming
  (degreeKernelGenerators (word := b.word) degree).findSome? fun entry =>
    let mask := entry.extractLsb' above.length rows.length
    if isBoundary mask then none else
      (findObstruction incoming mask).map fun dual => (maskIndices mask, dual.toNat)

private theorem supported_eq_of_pack_eq {word : BraidWord n} (degree : Int × Int) {v z : Pivot.Vector (State word)}
    (vGraded : supportedIn State.bidegree degree v) (zGraded : supportedIn State.bidegree degree z)
    (packed : pack (bidegreeStates word degree) v = pack (bidegreeStates word degree) z) : v = z := by
  funext t
  by_cases inGrade : t.bidegree = degree
  · exact (pack_eq_iff _ _ _).mp packed t ((mem_bidegreeStates t _).mpr inGrade)
  · exact (vGraded t inGrade).trans (zGraded t inGrade).symm

theorem findDegreeCycle_verified (b : Braid) (degree : Int × Int) {indices : List Nat} {dual : Nat}
    (found : findDegreeCycle b degree = some (indices, dual)) :
    checkDegreeCycle b degree indices dual = true := by
  let rows := bidegreeStates b.word degree
  let above := bidegreeStates b.word (degree.1+1, degree.2)
  obtain ⟨entry, present, foundMask⟩ := List.exists_of_findSome?_eq_some found
  let mask : BitVec rows.length := entry.extractLsb' above.length rows.length
  let obstruction := (findObstruction (incomingColumns b degree) mask).map (fun d => (maskIndices mask, d.toNat))
  have picked : obstruction = some (indices, dual) := by
    change (if prepareContains (incomingColumns b degree) mask then none else obstruction) =
      some (indices, dual) at foundMask
    split at foundMask
    next => cases foundMask
    next => exact foundMask
  obtain ⟨d, separates, equal⟩ := Option.map_eq_some_iff.mp picked
  cases equal
  obtain ⟨z, graded, closed, packed⟩ := (degreeKernelGenerators_span degree entry).mp (InSpan.column present)
  have zPacked : pack rows z = mask := by
    have high := congrArg (fun v => BitVec.extractLsb' above.length rows.length v) packed
    simpa only [BitVec.extractLsb'_append_eq_left] using high
  have iPacked : pack rows (degreeCochain b degree (maskIndices mask)) = mask :=
    pack_chosenStates_maskIndices rows (bidegreeStates_nodup _ _) mask
  have same := supported_eq_of_pack_eq degree (degreeCochain_supported b degree _) graded (iPacked.trans zPacked.symm)
  have tested := (degreeCycleClosed_correct b degree (maskIndices mask)).mpr (same.symm ▸ closed)
  rw [checkDegreeCycle, tested, Bool.true_and, degreeMask_eq, iPacked, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact (checkObstruction_correct _ _ _).mpr (findObstruction_sound separates)

/-- The search succeeds exactly when the bidegree contains a non-boundary cycle. -/
theorem findDegreeCycle_correct (b : Braid) (degree : Int × Int) :
    (findDegreeCycle b degree).isSome = true ↔
      ∃ (z : (LinearizedCube.complex b.word).Cycle), supportedIn State.bidegree degree z.val ∧
        ¬ ∃ w, (LinearizedCube.complex b.word).d w = z.val := by
  let rows := bidegreeStates b.word degree
  let above := bidegreeStates b.word (degree.1+1, degree.2)
  let high := fun (entry : BitVec (rows.length + above.length)) => entry.extractLsb' above.length rows.length
  constructor
  · intro found
    cases result : findDegreeCycle b degree with
    | none => simp [result] at found
    | some witness =>
      have accepted := findDegreeCycle_verified b degree (show findDegreeCycle b degree = some (witness.1, witness.2) from result)
      obtain ⟨closed, supported, notBoundary⟩ := checkedCycle_properties b degree witness.1 witness.2 accepted
      exact ⟨⟨degreeCochain b degree witness.1, closed⟩, supported, notBoundary⟩
  · rintro ⟨z, graded, notBoundary⟩
    cases result : findDegreeCycle b degree with
    | some => rfl
    | none =>
      exfalso
      have allFail := List.findSome?_eq_none_iff.mp result
      have boundaries {entry} (span : InSpan (degreeKernelGenerators (word := b.word) degree) entry) :
          InSpan (incomingColumns b degree) (high entry) := by
        induction span with
        | zero =>
          rw [show high (0 : BitVec (rows.length + above.length)) = 0 from BitVec.extractLsb'_zero]
          exact InSpan.zero
        | @add column rest present _ ih =>
          have failed := congrArg Option.isSome (allFail _ present)
          change (if prepareContains (incomingColumns b degree) (high column) then none else
            ((findObstruction (incomingColumns b degree) (high column)).map _)).isSome = false at failed
          rw [prepareContains_eq] at failed
          have hit : contains (incomingColumns b degree) (high column) = true := by
            cases test : contains (incomingColumns b degree) (high column) <;>
              simp [test, findObstruction_isSome] at failed ⊢
          change InSpan _ (BitVec.extractLsb' above.length rows.length (column ^^^ rest))
          rw [BitVec.extractLsb'_xor]
          exact ((contains_correct _ _).mp hit).xor ih
      have inKernel := (degreeKernelGenerators_span degree (pack rows z.val ++ (0 : BitVec above.length))).mpr
        ⟨z.val, graded, z.property, rfl⟩
      have packedBoundary := boundaries inKernel
      rw [show high (pack rows z.val ++ (0 : BitVec above.length)) = pack rows z.val from
        BitVec.extractLsb'_append_eq_left] at packedBoundary
      exact notBoundary ((incomingColumns_span_iff b degree graded).mp packedBoundary)

theorem checkDegreeCycle_sound (b : Braid) (degree : Int × Int) (indices : List Nat) (dual : Nat)
    (accepted : checkDegreeCycle b degree indices dual = true) :
    ∃ (cycle : (LinearizedCube.complex b.word).Cycle), supportedIn State.bidegree degree cycle.val ∧
      ¬ ∃ v, (LinearizedCube.complex b.word).d v = cycle.val := by
  obtain ⟨closed, support, notBoundary⟩ := checkedCycle_properties b degree indices dual accepted
  exact ⟨⟨degreeCochain b degree indices, closed⟩, support, notBoundary⟩

theorem NormalForm.zeroClass_coordinates {input : FiniteComplex} (r : NormalForm input) :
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

/-- The packed search succeeds exactly on the bidegrees of the normal-form table. -/
theorem findDegreeCycle_isSome (b : Braid) (degree : Int × Int) :
    (findDegreeCycle b degree).isSome = true ↔ degree ∈ homologyDegrees b := by
  rw [findDegreeCycle_correct]
  constructor
  · rintro ⟨z, graded, notBoundary⟩
    exact bidegree_mem_of_cycle b degree z graded notBoundary
  · intro member
    let r := braidNormalForm b
    obtain ⟨t, _, atDegree⟩ := List.mem_map.mp member
    let h := r.classOfCoordinates (basis t)
    have coordinates : r.homologyCoordinates h = basis t := r.homologyCoordinates_classOfCoordinates _
    have supported : supportedIn r.terminal.degree degree (r.homologyCoordinates h) := by
      rw [coordinates]
      intro s outside
      have different : t ≠ s := fun equal => outside (equal ▸ atDegree)
      simp [basis, different]
    obtain ⟨z, represents, zGraded⟩ := (r.homologyCoordinates_degree (q := degree)).mp supported
    refine ⟨z, zGraded, ?_⟩
    rintro ⟨w, boundary⟩
    have trivial : h = (ofBraid b).differential.zeroClass := by
      rw [← represents]
      apply Quotient.sound
      refine ⟨w, ?_⟩
      change (LinearizedCube.complex b.word).d w = add z.val zero
      rwa [add_zero]
    rw [trivial, r.zeroClass_coordinates] at coordinates
    have equal := congrFun coordinates t
    simp [basis, zero] at equal

/-- When Jones is one, its ordinary rank obstruction always admits a
certificate in a bidegree different from the unknot's. -/
theorem exists_degree_cycle_of_unitJones_of_rank (b : Braid) (unit : jonesCoefficient b = oneCoefficient)
    (rank : (homologyDegrees b).length ≠ 1) :
    ∃ degree, degree ≠ (0, 0) ∧ (findDegreeCycle b degree).isSome = true := by
  apply Classical.byContradiction
  intro absent
  have zeroDegree (degree : Int × Int) (member : degree ∈ homologyDegrees b) : degree = (0, 0) := by
    apply Classical.byContradiction
    intro outside
    exact absent ⟨degree, outside, (findDegreeCycle_isSome b degree).mpr member⟩
  apply rank (homology_rank_one_of_unit_of_parityPure b unit ?_)
  intro g gMember h hMember _
  rw [zeroDegree g gMember, zeroDegree h hMember]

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

private def correctionDegree (degree : Int × Int) : Int × Int := (degree.1+1, degree.2+2)

private def packedCorrection (b : Braid) (degree : Int × Int) (indices : List Nat) :
    BitVec (bidegreeStates b.word (correctionDegree degree)).length :=
  let chosen := chosenStates (bidegreeStates b.word degree) indices
  pack (bidegreeStates b.word (correctionDegree degree)) fun t =>
    sum chosen fun s => sum (List.finRange b.word.length) fun i =>
      BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.correctionRule i s t

private theorem packedCorrection_eq (b : Braid) (degree : Int × Int) (indices : List Nat) :
    packedCorrection b degree indices = pack (bidegreeStates b.word (correctionDegree degree))
      (BarNatanConjugation.correction (degreeCochain b degree indices)) := by
  let chosen := chosenStates (bidegreeStates b.word degree) indices
  unfold packedCorrection
  dsimp only
  apply congrArg (pack (bidegreeStates b.word (correctionDegree degree)))
  funext t
  let entry (s : State b.word) (i : Fin b.word.length) :=
    BarNatanConcreteSaddles.edgeCoefficient BarNatanConcreteSaddles.correctionRule i s t
  change sum chosen (fun s => sum (List.finRange b.word.length) (entry s)) =
    sum (states b.word) (fun s => sum (List.finRange b.word.length) (fun i => coefficient chosen s && entry s i))
  rw [← sum_coefficient (states b.word) (states_nodup _) mem_states chosen]
  exact sum_congr (fun s _ => (sum_and_left _ (entry s) (coefficient chosen s)).symm)

/-- Certify a nonzero first filtered differential on a supplied cycle.
Only the selected source states and the relevant target bidegree enter
the correction calculation. -/
def checkFirstDifferential (b : Braid) (degree : Int × Int) (source target : List Nat) (dual : Nat) : Bool :=
  degreeCycleClosed b degree source &&
    (packedCorrection b degree source == degreeMask b (correctionDegree degree) target) &&
    checkDegreeCycle b (correctionDegree degree) target dual

theorem checkFirstDifferential_sound (b : Braid) (degree : Int × Int) (source target : List Nat) (dual : Nat)
    (accepted : checkFirstDifferential b degree source target dual = true) :
    ∃ h : (ofBraid b).differential.Homology, (ofBraid b).hasDegree degree h ∧
      BarNatanConjugation.firstDifferential h ≠ (ofBraid b).differential.zeroClass := by
  obtain ⟨⟨closed, packed⟩, targetWitness⟩ :
      (degreeCycleClosed b degree source = true ∧
        packedCorrection b degree source = degreeMask b (correctionDegree degree) target) ∧
      checkDegreeCycle b (correctionDegree degree) target dual = true := by
    simpa only [checkFirstDifferential, Bool.and_eq_true, beq_iff_eq] using accepted
  obtain ⟨_, targetSupport, notBoundary⟩ := checkedCycle_properties b (correctionDegree degree) target dual targetWitness
  have sourceSupport := degreeCochain_supported b degree source
  have correctionSupport : supportedIn State.bidegree (correctionDegree degree)
      (BarNatanConjugation.correction (degreeCochain b degree source)) :=
    BarNatanConcreteSaddles.correction_supported sourceSupport
  rw [packedCorrection_eq, degreeMask_eq] at packed
  have correctionEq := supported_eq_of_pack_eq _ correctionSupport targetSupport packed
  let z : (ofBraid b).differential.Cycle :=
    ⟨degreeCochain b degree source, (degreeCycleClosed_correct b degree source).mp closed⟩
  refine ⟨Quotient.mk _ z, ⟨z, rfl, sourceSupport⟩, ?_⟩
  intro trivial
  obtain ⟨u, boundary⟩ := Quotient.exact trivial
  apply notBoundary
  refine ⟨u, ?_⟩
  change (LinearizedCube.complex b.word).d u = add (BarNatanConjugation.correction z.val) zero at boundary
  rw [add_zero, show z.val = degreeCochain b degree source from rfl, correctionEq] at boundary
  exact boundary

/-- A nonzero homogeneous class occupies its degree in the ordinary table. -/
theorem bidegree_mem_of_nonzero_class (b : Braid) (degree : Int × Int)
    {h : (ofBraid b).differential.Homology} (graded : (ofBraid b).hasDegree degree h)
    (nonzero : h ≠ (ofBraid b).differential.zeroClass) : degree ∈ homologyDegrees b := by
  obtain ⟨z, rfl, supported⟩ := graded
  apply bidegree_mem_of_cycle b degree z supported
  rintro ⟨w, boundary⟩
  apply nonzero
  apply Quotient.sound
  exact ⟨w, boundary.trans (add_zero z.val).symm⟩

/-- A nonzero first differential occupies two distinct ordinary bidegrees. -/
theorem bidegrees_mem_of_firstDifferential (b : Braid) (degree : Int × Int)
    {h : (ofBraid b).differential.Homology} (graded : (ofBraid b).hasDegree degree h)
    (nonzero : BarNatanConjugation.firstDifferential h ≠ (ofBraid b).differential.zeroClass) :
    degree ∈ homologyDegrees b ∧ (degree.1+1, degree.2+2) ∈ homologyDegrees b := by
  have sourceNonzero : h ≠ (ofBraid b).differential.zeroClass := by
    intro sourceZero
    exact nonzero ((congrArg BarNatanConjugation.firstDifferential sourceZero).trans
      BarNatanConjugation.firstDifferential_zero)
  exact ⟨bidegree_mem_of_nonzero_class b degree graded sourceNonzero,
    bidegree_mem_of_nonzero_class b _ (BarNatanConjugation.firstDifferential_degree b _ _ graded) nonzero⟩

private theorem degreeMask_maskIndices (b : Braid) (degree : Int × Int)
    (mask : BitVec (bidegreeStates b.word degree).length) :
    degreeMask b degree (maskIndices mask) = mask := by
  rw [degreeMask_eq]
  exact pack_chosenStates_maskIndices _ (bidegreeStates_nodup _ _) _

private theorem degreeCochain_maskIndices_pack (b : Braid) (degree : Int × Int)
    {v : Pivot.Vector (State b.word)} (graded : supportedIn State.bidegree degree v) :
    degreeCochain b degree (maskIndices (pack (bidegreeStates b.word degree) v)) = v := by
  apply supported_eq_of_pack_eq degree (degreeCochain_supported b degree _) graded
  rw [← degreeMask_eq, degreeMask_maskIndices]

private def kernelSourceMask (b : Braid) (degree : Int × Int)
    (entry : BitVec ((bidegreeStates b.word degree).length +
      (bidegreeStates b.word (degree.1+1, degree.2)).length)) :
    BitVec (bidegreeStates b.word degree).length :=
  entry.extractLsb' (bidegreeStates b.word (degree.1+1, degree.2)).length (bidegreeStates b.word degree).length

private theorem kernelSourceMask_append (b : Braid) (degree : Int × Int)
    (source : BitVec (bidegreeStates b.word degree).length) :
    kernelSourceMask b degree
      (source ++ (0 : BitVec (bidegreeStates b.word (degree.1+1, degree.2)).length)) = source :=
  BitVec.extractLsb'_append_eq_left

private def firstImageMask (b : Braid) (degree : Int × Int)
    (source : BitVec (bidegreeStates b.word degree).length) :
    BitVec (bidegreeStates b.word (correctionDegree degree)).length :=
  packedCorrection b degree (maskIndices source)

private theorem firstImageMask_pack (b : Braid) (degree : Int × Int)
    {v : Pivot.Vector (State b.word)} (graded : supportedIn State.bidegree degree v) :
    firstImageMask b degree (pack (bidegreeStates b.word degree) v) =
      pack (bidegreeStates b.word (correctionDegree degree)) (BarNatanConjugation.correction v) := by
  rw [firstImageMask, packedCorrection_eq, degreeCochain_maskIndices_pack b degree graded]

private theorem firstImageMask_zero (b : Braid) (degree : Int × Int) :
    firstImageMask b degree 0 = 0 := by
  rw [← pack_zero (bidegreeStates b.word degree), firstImageMask_pack b degree (v := zero) (fun _ _ => rfl),
    BarNatanConjugation.correction_zero, pack_zero]

private theorem firstImageMask_xor (b : Braid) (degree : Int × Int)
    (u v : BitVec (bidegreeStates b.word degree).length) :
    firstImageMask b degree (u ^^^ v) = firstImageMask b degree u ^^^ firstImageMask b degree v := by
  let x := degreeCochain b degree (maskIndices u)
  let y := degreeCochain b degree (maskIndices v)
  have xPacked : pack (bidegreeStates b.word degree) x = u := by
    change pack (bidegreeStates b.word degree) (degreeCochain b degree (maskIndices u)) = u
    rw [← degreeMask_eq, degreeMask_maskIndices]
  have yPacked : pack (bidegreeStates b.word degree) y = v := by
    change pack (bidegreeStates b.word degree) (degreeCochain b degree (maskIndices v)) = v
    rw [← degreeMask_eq, degreeMask_maskIndices]
  have xGraded := degreeCochain_supported b degree (maskIndices u)
  have yGraded := degreeCochain_supported b degree (maskIndices v)
  have xyPacked : pack (bidegreeStates b.word degree) (add x y) = u ^^^ v := by rw [pack_add, xPacked, yPacked]
  rw [← xyPacked, ← xPacked, ← yPacked, firstImageMask_pack b degree (xGraded.add yGraded),
    firstImageMask_pack b degree xGraded, firstImageMask_pack b degree yGraded,
    BarNatanConjugation.correction_add, pack_add]

/-- Find a nonzero first filtered differential in one source bidegree.
Test the correction on generators for the ordinary cycle space and
return a separating functional for the first image outside the target boundary span. -/
def findFirstDifferential (b : Braid) (degree : Int × Int) : Option (List Nat × List Nat × Nat) :=
  let incoming := incomingColumns b (correctionDegree degree)
  let isBoundary := prepareContains incoming
  (degreeKernelGenerators (word := b.word) degree).findSome? fun entry =>
    let source := kernelSourceMask b degree entry
    let target := firstImageMask b degree source
    if isBoundary target then none else
      (findObstruction incoming target).map fun dual => (maskIndices source, maskIndices target, dual.toNat)

theorem findFirstDifferential_verified (b : Braid) (degree : Int × Int) {source target : List Nat} {dual : Nat}
    (found : findFirstDifferential b degree = some (source, target, dual)) :
    checkFirstDifferential b degree source target dual = true := by
  let d := LinearizedCube.complex b.word
  let targetDegree := correctionDegree degree
  let targetRows := bidegreeStates b.word targetDegree
  let incoming := incomingColumns b targetDegree
  obtain ⟨entry, present, picked⟩ := List.exists_of_findSome?_eq_some found
  let sourceMask := kernelSourceMask b degree entry
  let targetMask := firstImageMask b degree sourceMask
  change (if prepareContains incoming targetMask then none else
    (findObstruction incoming targetMask).map fun m =>
      (maskIndices sourceMask, maskIndices targetMask, m.toNat)) = some (source, target, dual) at picked
  split at picked
  next => cases picked
  next =>
    obtain ⟨m, separates, same⟩ := Option.map_eq_some_iff.mp picked
    obtain ⟨sameSource, sameRest⟩ := Prod.mk.inj same
    obtain ⟨sameTarget, sameDual⟩ := Prod.mk.inj sameRest
    subst source target dual
    obtain ⟨z, graded, closed, packed⟩ := (degreeKernelGenerators_span degree entry).mp (InSpan.column present)
    have sourcePacked : pack (bidegreeStates b.word degree) z = sourceMask := by
      change _ = kernelSourceMask b degree entry
      rw [← packed, kernelSourceMask_append]
    have sourceEq : degreeCochain b degree (maskIndices sourceMask) = z := by
      rw [← sourcePacked, degreeCochain_maskIndices_pack b degree graded]
    have targetPacked : pack targetRows (BarNatanConjugation.correction z) = targetMask := by
      change _ = firstImageMask b degree sourceMask
      rw [← sourcePacked, firstImageMask_pack b degree graded]
    have targetEq : degreeCochain b targetDegree (maskIndices targetMask) = BarNatanConjugation.correction z := by
      rw [← targetPacked]
      exact degreeCochain_maskIndices_pack b targetDegree (BarNatanConcreteSaddles.correction_supported graded)
    have targetClosed : d.d (BarNatanConjugation.correction z) = zero :=
      (BarNatanConjugation.correction_commutes z).trans
        ((congrArg BarNatanConjugation.correction closed).trans BarNatanConjugation.correction_zero)
    simp only [checkFirstDifferential, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨(degreeCycleClosed_correct b degree _).mpr (sourceEq.symm ▸ closed), ?_⟩, ?_⟩
    · rw [degreeMask_maskIndices]
      rfl
    · rw [checkDegreeCycle, (degreeCycleClosed_correct b targetDegree _).mpr (targetEq.symm ▸ targetClosed),
        Bool.true_and, degreeMask_maskIndices, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact (checkObstruction_correct _ _ _).mpr (findObstruction_sound separates)

/-- The search succeeds exactly when the first differential is nonzero
on the indicated bidegree. -/
theorem findFirstDifferential_correct (b : Braid) (degree : Int × Int) :
    (findFirstDifferential b degree).isSome = true ↔
      ∃ h : (ofBraid b).differential.Homology, (ofBraid b).hasDegree degree h ∧
        BarNatanConjugation.firstDifferential h ≠ (ofBraid b).differential.zeroClass := by
  let d := LinearizedCube.complex b.word
  let targetDegree := correctionDegree degree
  let incoming := incomingColumns b targetDegree
  let image := fun entry => firstImageMask b degree (kernelSourceMask b degree entry)
  constructor
  · intro found
    cases result : findFirstDifferential b degree with
    | none => simp [result] at found
    | some witness =>
      obtain ⟨source, target, dual⟩ := witness
      exact checkFirstDifferential_sound b degree source target dual (findFirstDifferential_verified b degree result)
  · rintro ⟨h, ⟨z, rfl, graded⟩, nonzero⟩
    cases result : findFirstDifferential b degree with
    | some => rfl
    | none =>
      exfalso
      have allFail := List.findSome?_eq_none_iff.mp result
      have boundaries {entry} (span : InSpan (degreeKernelGenerators (word := b.word) degree) entry) :
          InSpan incoming (image entry) := by
        induction span with
        | zero =>
          change InSpan incoming (firstImageMask b degree (kernelSourceMask b degree 0))
          have sourceZero : kernelSourceMask b degree 0 = 0 := BitVec.extractLsb'_zero
          rw [sourceZero, firstImageMask_zero]
          exact InSpan.zero
        | @add column rest present _ ih =>
          have failed := congrArg Option.isSome (allFail _ present)
          change (if prepareContains incoming (image column) then none else
            ((findObstruction incoming (image column)).map _)).isSome = false at failed
          rw [prepareContains_eq] at failed
          have hit : contains incoming (image column) = true := by
            cases test : contains incoming (image column) <;>
              simp [test, findObstruction_isSome] at failed ⊢
          change InSpan incoming (firstImageMask b degree
            ((column ^^^ rest).extractLsb' (bidegreeStates b.word (degree.1+1, degree.2)).length
              (bidegreeStates b.word degree).length))
          rw [BitVec.extractLsb'_xor, firstImageMask_xor]
          exact ((contains_correct _ _).mp hit).xor ih
      have inKernel := (degreeKernelGenerators_span degree
        (pack (bidegreeStates b.word degree) z.val ++
          (0 : BitVec (bidegreeStates b.word (degree.1+1, degree.2)).length))).mpr
          ⟨z.val, graded, z.property, rfl⟩
      have packedBoundary := boundaries inKernel
      change InSpan incoming (firstImageMask b degree (kernelSourceMask b degree _)) at packedBoundary
      rw [kernelSourceMask_append, firstImageMask_pack b degree graded] at packedBoundary
      obtain ⟨w, boundary⟩ :=
        (incomingColumns_span_iff b targetDegree (BarNatanConcreteSaddles.correction_supported graded)).mp packedBoundary
      apply nonzero
      apply Quotient.sound
      refine ⟨w, ?_⟩
      change d.d w = add (BarNatanConjugation.correction z.val) zero
      rw [add_zero]
      exact boundary

private def correctionLiftDegree (degree : Int × Int) : Int × Int := (degree.1, degree.2+2)

private def packedCorrectionLiftBoundary (b : Braid) (degree : Int × Int) (middle : List Nat) :
    BitVec (bidegreeStates b.word (correctionDegree degree)).length :=
  outgoingImage (bidegreeStates b.word (correctionDegree degree))
    (chosenStates (bidegreeStates b.word (correctionLiftDegree degree)) middle)

private theorem packedCorrectionLiftBoundary_eq (b : Braid) (degree : Int × Int) (middle : List Nat) :
    packedCorrectionLiftBoundary b degree middle = pack (bidegreeStates b.word (correctionDegree degree))
      ((LinearizedCube.complex b.word).d (degreeCochain b (correctionLiftDegree degree) middle)) :=
  outgoingImage_eq _ _ (bidegreeStates_nodup _ _)

/-- Check an ordinary cycle, a preimage of its first correction, and a
non-boundary second correction. All matrices are local to the indicated
bidegrees. -/
def checkSecondCorrection (b : Braid) (degree : Int × Int) (source middle target : List Nat) (dual : Nat) : Bool :=
  let mid := correctionLiftDegree degree
  let tip := correctionDegree mid
  degreeCycleClosed b degree source &&
    (packedCorrection b degree source == packedCorrectionLiftBoundary b degree middle) &&
    (packedCorrection b mid middle == degreeMask b tip target) &&
    checkDegreeCycle b tip target dual

theorem checkSecondCorrection_sound (b : Braid) (degree : Int × Int) (source middle target : List Nat)
    (dual : Nat) (accepted : checkSecondCorrection b degree source middle target dual = true) :
    ∃ z : (LinearizedCube.complex b.word).Cycle, supportedIn State.bidegree degree z.val ∧
      ∃ w, supportedIn State.bidegree (degree.1, degree.2+2) w ∧
        (LinearizedCube.complex b.word).d w = BarNatanConjugation.correction z.val ∧
        ¬ ∃ u, (LinearizedCube.complex b.word).d u = BarNatanConjugation.correction w := by
  let mid := correctionLiftDegree degree
  let tip := correctionDegree mid
  let w := degreeCochain b mid middle
  obtain ⟨⟨⟨closed, first⟩, second⟩, targetCheck⟩ :
      ((degreeCycleClosed b degree source = true ∧
        packedCorrection b degree source = packedCorrectionLiftBoundary b degree middle) ∧
        packedCorrection b mid middle = degreeMask b tip target) ∧ checkDegreeCycle b tip target dual = true := by
    simpa only [checkSecondCorrection, Bool.and_eq_true, beq_iff_eq] using accepted
  obtain ⟨_, targetSupport, outside⟩ := checkedCycle_properties b tip target dual targetCheck
  have zGraded := degreeCochain_supported b degree source
  have wGraded := degreeCochain_supported b mid middle
  rw [packedCorrection_eq, packedCorrectionLiftBoundary_eq] at first
  rw [packedCorrection_eq, degreeMask_eq] at second
  have lifted := supported_eq_of_pack_eq (correctionDegree degree)
    (BarNatanConcreteSaddles.correction_supported zGraded) (LinearizedCube.complex_bidegree wGraded) first
  have image := supported_eq_of_pack_eq tip (BarNatanConcreteSaddles.correction_supported wGraded) targetSupport second
  refine ⟨⟨degreeCochain b degree source, (degreeCycleClosed_correct b degree source).mp closed⟩,
    zGraded, w, wGraded, lifted.symm, ?_⟩
  have imageEq : BarNatanConjugation.correction w = degreeCochain b tip target := image
  rw [imageEq]
  exact outside

/-- Every homogeneous two-step correction with non-boundary output
admits a certificate for the packed checker. -/
theorem exists_checkSecondCorrection (b : Braid) (degree : Int × Int)
    (z : (LinearizedCube.complex b.word).Cycle) (zGraded : supportedIn State.bidegree degree z.val)
    (w : Pivot.Vector (State b.word)) (wGraded : supportedIn State.bidegree (degree.1, degree.2+2) w)
    (lifted : (LinearizedCube.complex b.word).d w = BarNatanConjugation.correction z.val)
    (outside : ¬ ∃ u, (LinearizedCube.complex b.word).d u = BarNatanConjugation.correction w) :
    ∃ source middle target dual, checkSecondCorrection b degree source middle target dual = true := by
  let mid := correctionLiftDegree degree
  let tip := correctionDegree mid
  let d := LinearizedCube.complex b.word
  let image := BarNatanConjugation.correction w
  let source := maskIndices (pack (bidegreeStates b.word degree) z.val)
  let middle := maskIndices (pack (bidegreeStates b.word mid) w)
  let target := maskIndices (pack (bidegreeStates b.word tip) image)
  have sourceEq : degreeCochain b degree source = z.val := degreeCochain_maskIndices_pack b degree zGraded
  have middleEq : degreeCochain b mid middle = w := degreeCochain_maskIndices_pack b mid wGraded
  have targetEq : degreeCochain b tip target = image :=
    degreeCochain_maskIndices_pack b tip (BarNatanConcreteSaddles.correction_supported wGraded)
  have closed : d.d image = zero := by
    change d.d (BarNatanConjugation.correction w) = zero
    rw [BarNatanConjugation.correction_commutes, lifted, BarNatanConjugation.correction_square]
  obtain ⟨dual, checked⟩ := (findDegreeCycleObstruction_isSome b tip target).mp
    ((findDegreeCycleObstruction_correct b tip target).mpr (by rw [targetEq]; exact ⟨closed,outside⟩))
  refine ⟨source, middle, target, dual, ?_⟩
  have firstClosed := (degreeCycleClosed_correct b degree source).mpr (by rw [sourceEq]; exact z.property)
  simp only [checkSecondCorrection, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨firstClosed, by rw [packedCorrection_eq, packedCorrectionLiftBoundary_eq, sourceEq, middleEq, lifted]⟩,
    by rw [packedCorrection_eq, degreeMask_eq, middleEq, targetEq]⟩, checked⟩

end Jones.Khovanov.Reduction
