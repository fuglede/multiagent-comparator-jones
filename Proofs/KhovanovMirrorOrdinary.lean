import Proofs.BarNatanMirrorPairing
import Proofs.KhovanovBasepointSaddle

/-! The dual basis for the ordinary reduced differential keeps the
marked X and exchanges the two labels on every unmarked circle. -/

namespace Jones.Khovanov.MirrorCube

open ComponentGraph ConcreteCube ResolutionComponents SmoothingOrientation ChainBasis
open BraidSaddleConnectivity SaddleEnumeration ResolutionLabelDegree
open BarNatanConcreteSaddles
open BraidCubeDifferential (leftSource rightSource)

variable {n : Nat} {w : BraidWord n}

def dualLabels (l : Labeling) : Labeling :=
  l.map fun (c, a) => (c, if c.contains mark then a else !a)

theorem dualLabels_valid {cs : Components} {l : Labeling} (valid : l ∈ labelings cs) :
    dualLabels l ∈ labelings cs := by
  obtain ⟨circles, labels⟩ := (mem_labelings_iff cs l).mp valid
  refine (mem_labelings_iff _ _).mpr ⟨?_,?_⟩
  · simpa only [dualLabels, List.map_map, Function.comp_def] using circles
  · intro p hp marked
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact (ite_eq_left (List.contains_iff_mem.mpr marked)).trans (labels q hq marked)

@[simp] theorem dualLabels_twice (l : Labeling) : dualLabels (dualLabels l) = l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c,a⟩ := p
    by_cases marked : mark ∈ c <;>
      simp [dualLabels, marked] at ih ⊢ <;> rw [ih]

theorem dualLabels_degree (l : Labeling) : ChainBasis.labelDegree (dualLabels l) = -ChainBasis.labelDegree l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨c,a⟩ := p
    have head : ChainBasis.labelDegree (dualLabels ((c,a) :: rest)) =
        (if c.contains mark then 0 else ChainBasis.labelWeight (!a)) +
          ChainBasis.labelDegree (dualLabels rest) := by
      by_cases marked : mark ∈ c <;> simp [dualLabels, ChainBasis.labelDegree, marked]
    rw [head, ih]
    change (if c.contains mark then 0 else ChainBasis.labelWeight (!a)) - ChainBasis.labelDegree rest =
      -((if c.contains mark then 0 else ChainBasis.labelWeight a) + ChainBasis.labelDegree rest)
    by_cases marked : mark ∈ c <;> cases a <;>
      simp [ChainBasis.labelWeight, marked] <;> omega

/-- Dualize the enhanced state without changing the resolution. -/
def dualState (s : State w) : State w := ⟨s.bits, dualLabels s.labels, dualLabels_valid s.valid⟩

@[simp] theorem dualState_bits (s : State w) : (dualState s).bits = s.bits := rfl
@[simp] theorem dualState_labels (s : State w) : (dualState s).labels = dualLabels s.labels := rfl
@[simp] theorem dualState_twice (s : State w) : dualState (dualState s) = s := by
  cases s
  simp [dualState]

/-- Pair an ordinary enhanced state with the dual labeling in the mirror. -/
def ordinaryMirrorState (s : State w) : State (mirrorWord w) := mirrorState (dualState s)

def ordinaryUnmirrorState (s : State (mirrorWord w)) : State w := dualState (unmirrorState s)

@[simp] theorem ordinaryUnmirror_mirror (s : State w) :
    ordinaryUnmirrorState (ordinaryMirrorState s) = s := by
  simp [ordinaryUnmirrorState, ordinaryMirrorState]

@[simp] theorem ordinaryMirror_unmirror (s : State (mirrorWord w)) :
    ordinaryMirrorState (ordinaryUnmirrorState s) = s := by
  simp [ordinaryUnmirrorState, ordinaryMirrorState]

theorem ordinaryMirror_bidegree (s : State w) :
    (ordinaryMirrorState s).bidegree = (-s.bidegree.1, -s.bidegree.2) := by
  apply Prod.ext
  · exact homological_mirror (dualState s)
  · change (mirrorState (dualState s)).bidegree.2 = -s.bidegree.2
    rw [quantum_mirror, dualState_labels, dualLabels_degree]
    change -quantumShift w s.height + -ChainBasis.labelDegree s.labels =
      -(quantumShift w s.height + ChainBasis.labelDegree s.labels)
    omega

theorem ordinaryMirrorStates_perm (w : BraidWord n) :
    ((states w).map ordinaryMirrorState).Perm (states (mirrorWord w)) := by
  have injective : Function.Injective (ordinaryMirrorState (w := w)) := fun _ _ h => by
    simpa only [ordinaryUnmirror_mirror] using congrArg ordinaryUnmirrorState h
  apply (List.perm_ext_iff_of_nodup ((states_nodup w).map _ (fun _ _ h eq => h (injective eq)))
    (states_nodup (mirrorWord w))).mpr
  intro t
  exact ⟨fun _ => mem_states _, fun _ => List.mem_map.mpr ⟨ordinaryUnmirrorState t, mem_states _, ordinaryMirror_unmirror t⟩⟩

theorem dualState_color_of_unmarked (s : State w) {x : Vertex} (onGrid : x ∈ closedVertices n w.length)
    (unmarked : ¬ Connected (closedEdges (rows w s.bits)) x mark) : (dualState s).color x = !s.color x := by
  classical
  have grid : x ∈ closedVertices n (rows w s.bits).length := by simpa [rows] using onGrid
  obtain ⟨c,hc,hx,_⟩ := closedComponents_unique_block (rows w s.bits) grid
  have labels := (mem_labelings_iff _ _).mp s.valid
  obtain ⟨⟨c',a⟩,hp,eq⟩ := List.mem_map.mp (labels.1 ▸ hc)
  change c' = c at eq
  subst c'
  have dualMember : (c, if c.contains mark then a else !a) ∈ dualLabels s.labels :=
    List.mem_map_of_mem hp
  have noMark : mark ∉ c := fun member =>
    unmarked ((closedComponents_connected _ grid).mp ⟨c,hc,hx,member⟩)
  change vertexColor (dualLabels s.labels) x = _
  rw [vertexColor_of_circle _ (dualLabels_valid s.valid) dualMember hx,
    show s.color x = a from vertexColor_of_circle _ s.valid hp hx]
  simp [noMark]

theorem state_color_true_of_marked (s : State w) {x : Vertex}
    (path : Connected (closedEdges (rows w s.bits)) x mark) : s.color x = true :=
  (s.colored path).trans s.marked

open BasepointSaddle (ordinaryMerge ordinarySplit)
open FourTailFaces (saddleRule)

private theorem cut_of_join_of_unaffected (bridge : Bridge) {x y : Vertex}
    (path : Connected bridge.joined x y) (untouched : ¬ bridge.Affected x) :
    Connected bridge.edges x y := by
  induction path with
  | refl _ => exact .refl _
  | @edge x y h =>
    rcases List.mem_append.mp h with old | new
    · exact .edge old
    · have eq : x = bridge.a := congrArg Prod.fst (List.mem_singleton.mp new)
      apply False.elim
      apply untouched
      apply Or.inl
      exact eq.symm ▸ Connected.refl bridge.a
  | symm p ih => exact (ih (fun h => untouched ((bridge.affected_join p).mp h))).symm
  | trans p _ ih ih' =>
    exact (ih untouched).trans (ih' (fun h => untouched ((bridge.affected_join p).mpr h)))

private theorem connected_a_iff_affected (bridge : Bridge) (x : Vertex) :
    Connected bridge.joined bridge.a x ↔ bridge.Affected x := by
  constructor
  · intro path
    exact (bridge.affected_join path).mp (.inl (.refl _))
  · rintro (left | right)
    · exact bridge.lift left
    · exact bridge.connected_join.trans (bridge.lift right)

private def dualColor (isMarked x : Bool) : Bool := if isMarked then x else !x

private theorem local_merge_dual_split (aMarked bMarked a b c : Bool)
    (separate : (aMarked && bMarked) = false)
    (aColor : aMarked = true → a = true) (bColor : bMarked = true → b = true)
    (cColor : (aMarked || bMarked) = true → c = true) :
    ordinaryMerge a b c =
      ordinarySplit (dualColor (aMarked || bMarked) c) (dualColor aMarked a) (dualColor bMarked b) := by
  cases aMarked <;> cases bMarked <;> cases a <;> cases b <;> cases c <;>
    simp_all [dualColor] <;> decide

private theorem dual_color_read (s : State w) {x : Vertex} (onGrid : x ∈ closedVertices n w.length)
    (flag : Bool) (marked : flag = true ↔ Connected (closedEdges (rows w s.bits)) x mark) :
    (dualState s).color x = dualColor flag (s.color x) := by
  cases flag with
  | false =>
    exact dualState_color_of_unmarked s onGrid (fun h => Bool.false_ne_true (marked.mpr h))
  | true =>
    have path := marked.mp rfl
    exact (state_color_true_of_marked (dualState s) path).trans (state_color_true_of_marked s path).symm

private theorem bridge_merge_dual_split (bridge : Bridge) (fine coarse : State w)
    (aGrid : bridge.a ∈ closedVertices n w.length) (bGrid : bridge.b ∈ closedVertices n w.length)
    (cut : ∀ x y, Connected (closedEdges (rows w fine.bits)) x y ↔ Connected bridge.edges x y)
    (joined : ∀ x y, Connected (closedEdges (rows w coarse.bits)) x y ↔ Connected bridge.joined x y) :
    ordinaryMerge (fine.color bridge.a) (fine.color bridge.b) (coarse.color bridge.a) =
      ordinarySplit ((dualState coarse).color bridge.a) ((dualState fine).color bridge.a)
        ((dualState fine).color bridge.b) := by
  classical
  let aMarked := decide (Connected bridge.edges bridge.a mark)
  let bMarked := decide (Connected bridge.edges bridge.b mark)
  have aFlag : aMarked = true ↔ Connected bridge.edges bridge.a mark := ⟨of_decide_eq_true, decide_eq_true⟩
  have bFlag : bMarked = true ↔ Connected bridge.edges bridge.b mark := ⟨of_decide_eq_true, decide_eq_true⟩
  have cFlag : (aMarked || bMarked) = true ↔ Connected bridge.joined bridge.a mark := by
    rw [Bool.or_eq_true, aFlag, bFlag, connected_a_iff_affected bridge]
    rfl
  have separate : (aMarked && bMarked) = false := Bool.eq_false_iff.mpr fun h =>
    bridge.separate ((aFlag.mp (Bool.and_eq_true_iff.mp h).1).trans
      (bFlag.mp (Bool.and_eq_true_iff.mp h).2).symm)
  rw [dual_color_read fine aGrid aMarked (aFlag.trans (cut _ _).symm),
    dual_color_read fine bGrid bMarked (bFlag.trans (cut _ _).symm),
    dual_color_read coarse aGrid (aMarked || bMarked) (cFlag.trans (joined _ _).symm)]
  exact local_merge_dual_split _ _ _ _ _ separate
    (fun h => state_color_true_of_marked fine ((cut _ _).mpr (aFlag.mp h)))
    (fun h => state_color_true_of_marked fine ((cut _ _).mpr (bFlag.mp h)))
    (fun h => state_color_true_of_marked coarse ((joined _ _).mpr (cFlag.mp h)))

private theorem bridge_passive_dual (bridge : Bridge) (fine coarse : State w)
    (cut : ∀ x y, Connected (closedEdges (rows w fine.bits)) x y ↔ Connected bridge.edges x y)
    (joined : ∀ x y, Connected (closedEdges (rows w coarse.bits)) x y ↔ Connected bridge.joined x y) :
    (∀ x, ¬bridge.Affected x → fine.color x = coarse.color x) ↔
      (∀ x, ¬bridge.Affected x → (dualState fine).color x = (dualState coarse).color x) := by
  classical
  have same (x : Vertex) (off : ¬bridge.Affected x) :
      Connected (closedEdges (rows w fine.bits)) x mark ↔ Connected (closedEdges (rows w coarse.bits)) x mark := by
    rw [cut,joined]
    exact ⟨bridge.lift, fun p => cut_of_join_of_unaffected bridge p off⟩
  have pointwise (x : Vertex) (off : ¬bridge.Affected x) :
      fine.color x = coarse.color x ↔ (dualState fine).color x = (dualState coarse).color x := by
    by_cases grid : x ∈ closedVertices n w.length
    · by_cases marked : Connected (closedEdges (rows w fine.bits)) x mark
      · have markCoarse := (same x off).mp marked
        rw [state_color_true_of_marked fine marked, state_color_true_of_marked coarse markCoarse,
          state_color_true_of_marked (dualState fine) marked, state_color_true_of_marked (dualState coarse) markCoarse]
      · rw [dualState_color_of_unmarked fine grid marked,
          dualState_color_of_unmarked coarse grid (fun h => marked ((same x off).mpr h))]
        exact ⟨congrArg Bool.not, fun h => by simpa only [Bool.not_not] using congrArg Bool.not h⟩
    · rw [fine.padding x grid, coarse.padding x grid, (dualState fine).padding x grid, (dualState coarse).padding x grid]
  exact ⟨fun h x off => (pointwise x off).mp (h x off), fun h x off => (pointwise x off).mpr (h x off)⟩

private theorem rule_as_incident (split a b c e : Bool) :
    (if saddleRule split a b c e then (1 : Int) else 0) =
      if split then ordinarySplit a c e else ordinaryMerge a b c := by
  cases split <;> rfl

private theorem local_ordinary_dual_reverse (i : Fin w.length) (s t : State w)
    (enabled : s.bits i = false) (raised : t.bits = raise s.bits i) :
    localCoefficient saddleRule i (dualState t) (dualState s) =
      localCoefficient saddleRule i s t := by
  let bridge := switchBridge (orientedRows w s.bits) (rowAt_spec w s.bits i)
  have aEq : bridge.a = leftSource w i := rfl
  have bEq : bridge.b = rightSource w i := rfl
  have aGrid : bridge.a ∈ closedVertices n w.length := by simpa [aEq, rows] using leftSource_mem w s.bits i
  have bGrid : bridge.b ∈ closedVertices n w.length := by simpa [bEq, rows] using rightSource_mem w s.bits i
  let changed := (orientedRows w s.bits).set i.val ((atCrossing w s.bits i).1, !(atCrossing w s.bits i).2)
  have conn :
      ((∀ x y, Connected (graph (orientedRows w s.bits)) x y ↔ Connected bridge.edges x y) ∧
        (∀ x y, Connected (graph changed) x y ↔ Connected bridge.joined x y)) ∨
      ((∀ x y, Connected (graph (orientedRows w s.bits)) x y ↔ Connected bridge.joined x y) ∧
        (∀ x y, Connected (graph changed) x y ↔ Connected bridge.edges x y)) :=
    switch_connectivity (orientedRows w s.bits) (rowAt_spec w s.bits i)
  have hChange : changed = orientedRows w t.bits := (orientedRows_raised i s t enabled raised).symm
  rw [hChange] at conn
  have passive (x : Vertex) (u : State w)
      (rel : (∀ x y, Connected (graph (orientedRows w u.bits)) x y ↔ Connected bridge.edges x y) ∨
        (∀ x y, Connected (graph (orientedRows w u.bits)) x y ↔ Connected bridge.joined x y)) :
      BraidFaceQuotient.outsideSaddle (graph (orientedRows w u.bits)) (leftSource w i) (rightSource w i) x ↔
        ¬bridge.Affected x := by
    rw [← aEq, ← bEq]
    exact BarNatanGeometricSaddles.outside_cut_iff bridge rel x
  have cutSplit (u : State w)
      (rel : ∀ x y, Connected (graph (orientedRows w u.bits)) x y ↔ Connected bridge.edges x y) :
      splitAt i u = false := Bool.eq_false_iff.mpr fun h =>
    bridge.separate ((rel _ _).mp (by simpa only [aEq, bEq] using (splitAt_iff i u).mp h))
  have joinedSplit (u : State w)
      (rel : ∀ x y, Connected (graph (orientedRows w u.bits)) x y ↔ Connected bridge.joined x y) :
      splitAt i u = true :=
    (splitAt_iff i u).mpr (by simpa only [aEq, bEq] using (rel _ _).mpr bridge.connected_join)
  have splitDual (u : State w) : splitAt i (dualState u) = splitAt i u := rfl
  have readRule (a b c d : Bool) (x y z v : Bool) (s₀ t₀ : Bool)
      (eq : (if s₀ then ordinarySplit a c d else ordinaryMerge a b c) =
        (if t₀ then ordinarySplit x z v else ordinaryMerge x y z)) :
      saddleRule s₀ a b c d = saddleRule t₀ x y z v := by
    rw [← rule_as_incident, ← rule_as_incident] at eq
    generalize saddleRule s₀ a b c d = left at eq ⊢
    generalize saddleRule t₀ x y z v = right at eq ⊢
    cases left <;> cases right <;> simp_all
  apply Bool.eq_iff_iff.mpr
  rw [localCoefficient_iff, localCoefficient_iff]
  simp only [dualState_bits, splitDual]
  rcases conn with ⟨cut,joined⟩ | ⟨joined,cut⟩
  · have equiv := bridge_passive_dual bridge s t cut joined
    have rule := bridge_merge_dual_split bridge s t aGrid bGrid cut joined
    rw [aEq,bEq] at rule
    have rules : saddleRule (splitAt i (dualState t))
        ((dualState t).color (leftSource w i)) ((dualState t).color (rightSource w i))
        ((dualState s).color (leftSource w i)) ((dualState s).color (rightSource w i)) =
      saddleRule (splitAt i s) (s.color (leftSource w i)) (s.color (rightSource w i))
        (t.color (leftSource w i)) (t.color (rightSource w i)) := by
      apply readRule
      rw [splitDual, joinedSplit t joined, cutSplit s cut]
      exact rule.symm
    rw [splitDual] at rules
    rw [rules]
    simp only [passive _ t (.inr joined), passive _ s (.inl cut)]
    exact and_congr_left (fun _ => (forall_congr' fun x => forall_congr' fun _ => eq_comm).trans equiv.symm)
  · have equiv := bridge_passive_dual bridge t s cut joined
    have rule := bridge_merge_dual_split bridge (dualState t) (dualState s) aGrid bGrid cut joined
    rw [dualState_twice,dualState_twice,aEq,bEq] at rule
    have rules : saddleRule (splitAt i (dualState t))
        ((dualState t).color (leftSource w i)) ((dualState t).color (rightSource w i))
        ((dualState s).color (leftSource w i)) ((dualState s).color (rightSource w i)) =
      saddleRule (splitAt i s) (s.color (leftSource w i)) (s.color (rightSource w i))
        (t.color (leftSource w i)) (t.color (rightSource w i)) := by
      apply readRule
      rw [splitDual, cutSplit t cut, joinedSplit s joined]
      exact rule
    rw [splitDual] at rules
    rw [rules]
    simp only [passive _ t (.inl cut), passive _ s (.inr joined)]
    exact and_congr_left (fun _ => equiv.symm.trans (forall_congr' fun x => forall_congr' fun _ => eq_comm))

@[simp] theorem mirror_left_source (w : BraidWord n) (i : Fin w.length) :
    leftSource (mirrorWord w) (mirrorIndex w i) = leftSource w i := by
  simp [leftSource, mirrorIndex, mirrorWord] <;> rfl

@[simp] theorem mirror_right_source (w : BraidWord n) (i : Fin w.length) :
    rightSource (mirrorWord w) (mirrorIndex w i) = rightSource w i := by
  simp [rightSource, mirrorIndex, mirrorWord] <;> rfl

theorem mirror_localCoefficient (rule : Bool → Bool → Bool → Bool → Bool → Bool)
    (i : Fin w.length) (s t : State w) :
    localCoefficient rule (mirrorIndex w i) (mirrorState s) (mirrorState t) = localCoefficient rule i s t := by
  simp only [localCoefficient, mirrorState_bits, rows_mirror, mirror_left_source, mirror_right_source, mirrorState_color]

/-- At each ordinary edge, exchanging the saddle direction in the mirror
transposes the coefficient in the dual reduced basis. -/
theorem ordinaryMirror_edge (i : Fin w.length) (s t : State w) :
    edgeCoefficient saddleRule (mirrorIndex w i) (ordinaryMirrorState t) (ordinaryMirrorState s) =
      edgeCoefficient saddleRule i s t := by
  apply Bool.eq_iff_iff.mpr
  rw [edgeCoefficient_iff, edgeCoefficient_iff]
  unfold ordinaryMirrorState
  simp only [← and_assoc]
  rw [← mirror_uphill_iff i (dualState s) (dualState t), mirror_localCoefficient]
  change ((s.bits i = false ∧ t.bits = raise s.bits i) ∧ localCoefficient saddleRule i (dualState t) (dualState s) = true) ↔
    ((s.bits i = false ∧ t.bits = raise s.bits i) ∧ localCoefficient saddleRule i s t = true)
  exact and_congr_right (fun h => by rw [local_ordinary_dual_reverse i s t h.1 h.2])

open Pivot Linearization

def ordinaryMatrix (s t : State w) : Bool :=
  sum (List.finRange w.length) (fun i => edgeCoefficient saddleRule i s t)

theorem ordinaryMirror_matrix (s t : State w) :
    ordinaryMatrix (ordinaryMirrorState t) (ordinaryMirrorState s) = ordinaryMatrix s t := by
  unfold ordinaryMatrix
  rw [← sum_perm (mirrorIndices_perm w), sum_map_eq]
  exact sum_congr (fun i _ => ordinaryMirror_edge i s t)

theorem ordinary_apply (v : Vector (State w)) :
    (LinearizedCube.complex w).d v = matrixApply (states w) ordinaryMatrix v := by
  change extend (states w) (cubeSteps w).differential v = _
  rw [← extendWith_ordinary]
  funext t
  unfold extendWith matrixApply ordinaryMatrix
  exact sum_congr (fun s _ => sum_and_left _ _ _)

def ordinaryMirrorPair (v : Vector (State w)) (z : Vector (State (mirrorWord w))) : Bool :=
  dot (states w) v (z ∘ ordinaryMirrorState)

theorem ordinaryMirrorPair_differential (v : Vector (State w)) (z : Vector (State (mirrorWord w))) :
    ordinaryMirrorPair ((LinearizedCube.complex w).d v) z =
      ordinaryMirrorPair v ((LinearizedCube.complex (mirrorWord w)).d z) := by
  rw [ordinaryMirrorPair, ordinaryMirrorPair, ordinary_apply, ordinary_apply, dot_matrix]
  have transpose :
      matrixApply (states w) (fun t s => ordinaryMatrix s t) (z ∘ ordinaryMirrorState) =
        matrixApply (states (mirrorWord w)) ordinaryMatrix z ∘ ordinaryMirrorState := by
    funext t
    change sum (states w) (fun s => z (ordinaryMirrorState s) && ordinaryMatrix t s) =
      sum (states (mirrorWord w)) (fun s => z s && ordinaryMatrix s (ordinaryMirrorState t))
    rw [← sum_perm (ordinaryMirrorStates_perm w), sum_map_eq]
    exact sum_congr (fun s _ => by rw [ordinaryMirror_matrix])
  rw [transpose]

end Jones.Khovanov.MirrorCube
