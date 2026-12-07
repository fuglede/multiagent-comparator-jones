import Proofs.KhovanovLinearizedCube
import Proofs.KhovanovFilteredPivot

/-! The unreduced braid cube keeps the existing reduced enhancement and
one extra Boolean label on the circle containing the mark. -/

namespace Jones.Khovanov.UnreducedCube

open ComponentGraph CutPermutation ResolutionComponents ChainBasis ConcreteCube SaddleEnumeration

variable {n : Nat} {word : BraidWord n}

private theorem mark_in_grid (n m : Nat) : mark ∈ closedVertices n m := by
  simp [mem_closedVertices, mark]

private def recolor (rows : ResolvedRows n) (label : Bool) (color : Vertex → Bool) : Vertex → Bool :=
  fun x => if sameCircle rows mark x then label else color x

private theorem recolor_mark (rows : ResolvedRows n) (label : Bool) (color : Vertex → Bool) :
    recolor rows label color mark = label := by
  have onCircle := (sameCircle_iff_connected rows (mark_in_grid n rows.length)).mpr (.refl _)
  simp [recolor, onCircle]

private theorem recolor_constant (rows : ResolvedRows n) (label : Bool) {color : Vertex → Bool}
    (constant : Coloring (closedEdges rows) color) : Coloring (closedEdges rows) (recolor rows label color) := by
  intro x y path
  have test : sameCircle rows mark x = sameCircle rows mark y := by
    apply Bool.eq_iff_iff.mpr
    rw [sameCircle_iff_connected rows (mark_in_grid n rows.length),
      sameCircle_iff_connected rows (mark_in_grid n rows.length)]
    exact ⟨fun h => h.trans path, fun h => h.trans path.symm⟩
  simp [recolor, test, constant path]

private theorem recolor_padding (rows : ResolvedRows n) (label : Bool) {color : Vertex → Bool}
    (padded : ∀ x ∉ closedVertices n rows.length, color x = false)
    {x : Vertex} (outside : x ∉ closedVertices n rows.length) :
    recolor rows label color x = false := by
  have away : sameCircle rows mark x ≠ true := by
    intro test
    have path := (sameCircle_iff_connected rows (mark_in_grid n rows.length)).mp test
    rcases ResolutionLabeling.connected_grid path with h | ⟨_, hx⟩
    · exact outside (h ▸ mark_in_grid n rows.length)
    · exact outside hx
  simp [recolor, away, padded x outside]

private theorem recolor_same (rows : ResolvedRows n) {color : Vertex → Bool}
    (constant : Coloring (closedEdges rows) color) : recolor rows (color mark) color = color := by
  funext x
  by_cases test : sameCircle rows mark x = true
  · have path := (sameCircle_iff_connected rows (mark_in_grid n rows.length)).mp test
    simp [recolor, test, constant path]
  · simp [recolor, test]

private theorem recolor_twice (rows : ResolvedRows n) (a b : Bool) (color : Vertex → Bool) :
    recolor rows a (recolor rows b color) = recolor rows a color := by
  funext x
  by_cases test : sameCircle rows mark x = true <;> simp [recolor, test]

/-- The marked circle's label is independent of the reduced enhancement. -/
abbrev State (word : BraidWord n) := ConcreteCube.State word × Bool

def color (s : State word) : Vertex → Bool := recolor (rows word s.1.bits) s.2 s.1.color

theorem colored (s : State word) : Coloring (closedEdges (rows word s.1.bits)) (color s) :=
  recolor_constant _ _ s.1.colored

theorem padded (s : State word) : ∀ x ∉ closedVertices n word.length, color s x = false := by
  intro x outside
  exact recolor_padding _ _ (by simpa [rows] using s.1.padding) (by simpa [rows] using outside)

theorem color_mark (s : State word) : color s mark = s.2 := recolor_mark _ _ _

theorem color_of_unmarked (s : State word) {x : Vertex}
    (unmarked : ¬ Connected (closedEdges (rows word s.1.bits)) x mark) : color s x = s.1.color x := by
  have away : sameCircle (rows word s.1.bits) mark x ≠ true :=
    fun h => unmarked ((sameCircle_iff_connected _ (mark_in_grid _ _)).mp h).symm
  simp [color,recolor,away]

theorem color_marked (s : ConcreteCube.State word) : color (s, true) = s.color := by
  change recolor (rows word s.bits) true s.color = _
  rw [← s.marked]
  exact recolor_same _ s.colored

private theorem color_normalize (s : State word) : recolor (rows word s.1.bits) true (color s) = s.1.color := by
  rw [color, recolor_twice]
  exact color_marked s.1

def toEnhancement (s : State word) : BraidCubeDifferential.Enhancement word :=
  (s.1.bits, color s)

theorem toEnhancement_injective : Function.Injective (toEnhancement (word := word)) := by
  intro s t same
  have bits : s.1.bits = t.1.bits := congrArg Prod.fst same
  have colors : color s = color t := congrArg Prod.snd same
  have marks : s.2 = t.2 := by
    rw [← color_mark s, ← color_mark t, colors]
  have normalized : s.1.color = t.1.color := by
    rw [← color_normalize s, ← color_normalize t, bits, colors]
  exact Prod.ext (ConcreteCube.State.ext_by_bits_color bits normalized) marks

/-- Every padded circle coloring is represented by a reduced enhancement
with its original marked label recorded separately. -/
theorem exists_color (bits : Fin word.length → Bool) (c : Vertex → Bool)
    (constant : Coloring (closedEdges (rows word bits)) c)
    (padding : ∀ x ∉ closedVertices n word.length, c x = false) :
    ∃ s : State word, s.1.bits = bits ∧ color s = c := by
  let r := rows word bits
  let normalized := recolor r true c
  have markTrue : normalized mark = true := recolor_mark _ _ _
  have constant' : Coloring (closedEdges r) normalized := recolor_constant _ _ constant
  have padding' : ∀ x ∉ closedVertices n r.length, normalized x = false :=
    fun _ outside => recolor_padding _ _ (by simpa [r, rows] using padding) outside
  let l := readColor (closedComponents r) normalized
  let reduced : ConcreteCube.State word := ⟨bits, l, readColor_mem r (fun path => constant' path) markTrue⟩
  have read : reduced.color = normalized := vertexColor_readColor r (fun path => constant' path) markTrue padding'
  refine ⟨(reduced, c mark), rfl, ?_⟩
  change recolor r (c mark) reduced.color = c
  rw [read, show normalized = recolor r true c from rfl, recolor_twice, recolor_same r constant]

private def withMarkedLabels (basis : List (ConcreteCube.State word)) : List (State word) :=
  basis.flatMap fun s => [(s, false), (s, true)]

/-- The unreduced basis of a fixed cube vertex. -/
def vertexStates (word : BraidWord n) (bits : Fin word.length → Bool) : List (State word) :=
  withMarkedLabels
  ((labelings (closedComponents (rows word bits))).attach.map fun t =>
    (⟨bits, t.val, t.property⟩ : ConcreteCube.State word))

theorem mem_vertexStates (bits : Fin word.length → Bool) (s : State word) :
    s ∈ vertexStates word bits ↔ s.1.bits = bits := by
  constructor
  · intro member
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp member
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_cons.mp h with h | h
    · exact congrArg (fun x : State word => x.1.bits) h
    · exact congrArg (fun x : State word => x.1.bits) (List.mem_singleton.mp h)
  · obtain ⟨⟨b, l, hl⟩, markLabel⟩ := s
    intro same
    change b = bits at same
    subst b
    refine List.mem_flatMap.mpr ⟨⟨bits, l, hl⟩, List.mem_map.mpr ⟨⟨l, hl⟩, List.mem_attach _ _, rfl⟩, ?_⟩
    cases markLabel <;> simp

private theorem withMarkedLabels_nodup {basis : List (ConcreteCube.State word)} (nd : basis.Nodup) :
    (withMarkedLabels basis).Nodup := by
  rw [withMarkedLabels, List.Nodup, List.pairwise_flatMap]
  have fst_eq (r : ConcreteCube.State word) (s : State word) (h : s ∈ [(r, false), (r, true)]) : s.1 = r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> exact congrArg Prod.fst h
  refine ⟨fun r _ => by simp, nd.imp ?_⟩
  intro a b ne s hs t ht eq
  exact ne ((fst_eq a s hs).symm.trans ((congrArg Prod.fst eq).trans (fst_eq b t ht)))

theorem vertexStates_nodup (bits : Fin word.length → Bool) : (vertexStates word bits).Nodup := by
  apply withMarkedLabels_nodup
  apply List.pairwise_map.mpr
  have h := labelings_nodup (closedComponents (rows word bits))
  rw [← List.map_id (labelings (closedComponents (rows word bits))), ← List.attach_map_val] at h
  exact (List.pairwise_map.mp h).imp (fun ne eq => ne (congrArg ConcreteCube.State.labels eq))

/-- One uphill edge, using exactly the ordinary Frobenius coefficient
and allowing both choices on the marked target circle. -/
def edge (i : Fin word.length) (s : State word) : List (State word) :=
  if s.1.bits i then [] else
    (vertexStates word (raise s.1.bits i)).filter fun t =>
      allowed (rows word s.1.bits) (BraidCubeDifferential.leftSource word i)
        (BraidCubeDifferential.rightSource word i) (color s) (color t)

theorem mem_edge_iff (i : Fin word.length) (s t : State word) :
    t ∈ edge i s ↔ s.1.bits i = false ∧ t.1.bits = raise s.1.bits i ∧
      allowed (rows word s.1.bits) (BraidCubeDifferential.leftSource word i)
        (BraidCubeDifferential.rightSource word i) (color s) (color t) = true := by
  cases h : s.1.bits i <;> simp [edge, h, mem_vertexStates]

theorem edge_nodup (i : Fin word.length) (s : State word) : (edge i s).Nodup := by
  unfold edge
  split
  · exact List.nodup_nil
  · exact (vertexStates_nodup _).filter _

theorem mem_edge_saddle (i : Fin word.length) {s t : State word} (member : t ∈ edge i s) :
    BraidFaceQuotient.SaddleAllowed (closedEdges (rows word s.1.bits))
      (BraidCubeDifferential.leftSource word i) (BraidCubeDifferential.rightSource word i)
      (color s) (color t) :=
  (allowed_iff _ (leftSource_mem word s.1.bits i) (rightSource_mem word s.1.bits i)
    (fun x hx => (padded s x (by simpa [rows] using hx)).trans (padded t x (by simpa [rows] using hx)).symm)).mp
    ((mem_edge_iff i s t).mp member).2.2

/-- In the reference color representation the executable edge enumerates
every output, with its multiplicity. -/
theorem edge_colors (i : Fin word.length) (s : State word) (enabled : s.1.bits i = false) :
    ((edge i s).map color).Perm
      (ResolutionLabeling.saddleImages (rows word s.1.bits) (rows word (raise s.1.bits i))
        (BraidCubeDifferential.leftSource word i) (BraidCubeDifferential.rightSource word i) (color s)) := by
  let r := rows word s.1.bits
  let next := rows word (raise s.1.bits i)
  let u := BraidCubeDifferential.leftSource word i
  let v := BraidCubeDifferential.rightSource word i
  let images := ResolutionLabeling.saddleImages r next u v (color s)
  have decoded : ((edge i s).map color).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (edge_nodup i s)
    intro a b ha hb distinct colors
    have same := ((mem_edge_iff i s a).mp ha).2.1.trans ((mem_edge_iff i s b).mp hb).2.1.symm
    exact distinct (toEnhancement_injective (Prod.ext same colors))
  have len : next.length = r.length := by simp [next, r, rows]
  have hu : u ∈ closedVertices n r.length := leftSource_mem word s.1.bits i
  have hv : v ∈ closedVertices n r.length := rightSource_mem word s.1.bits i
  apply (List.perm_ext_iff_of_nodup decoded (ResolutionLabeling.saddleImages_nodup r next u v (color s))).mpr
  intro c
  constructor
  · intro member
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp member
    have bits := ((mem_edge_iff i s t).mp ht).2.1
    exact (ResolutionLabeling.mem_saddleImages r next u v len hu hv _ _).mpr
      ⟨by
        change Coloring (closedEdges (rows word (raise s.1.bits i))) (color t)
        rw [← bits]
        exact colored t, mem_edge_saddle i ht⟩
  · intro member
    have inColors : c ∈ ResolutionLabeling.colorings next (color s) := by
      classical
      change c ∈ images at member
      unfold images ResolutionLabeling.saddleImages at member
      exact (List.mem_filter.mp member).1
    obtain ⟨constant, padding⟩ := ResolutionLabeling.mem_colorings next |>.mp inColors
    have padded' (x : Vertex) (outside : x ∉ closedVertices n word.length) : c x = false := by
      have hx : x ∉ closedVertices n next.length := by simpa [next, rows] using outside
      exact (padding x hx).trans (padded s x outside)
    obtain ⟨t, bits, colors⟩ := exists_color (raise s.1.bits i) c constant padded'
    have saddle := (ResolutionLabeling.mem_saddleImages r next u v len hu hv _ _).mp member
    refine List.mem_map.mpr ⟨t, (mem_edge_iff i s t).mpr ⟨enabled, bits, ?_⟩, colors⟩
    rw [colors]
    exact (allowed_iff r hu hv (fun x hx => (padded s x (by simpa [r, rows] using hx)).trans
      (padded' x (by simpa [r, rows] using hx)).symm)).mpr saddle.2

theorem edge_preserves_mark (i : Fin word.length) {s t : State word} (member : t ∈ edge i s)
    (marked : s.2 = true) : t.2 = true := by
  obtain ⟨enabled, targetBits, _⟩ := (mem_edge_iff i s t).mp member
  let r := orientedRows word s.1.bits
  let row := atCrossing word s.1.bits i
  have targetRows : orientedRows word t.1.bits = r.set i.val (row.1, !row.2) := by
    rw [targetBits]
    exact BraidCubeDifferential.rows_raise word s.1.bits i enabled
  have coloredTarget : Coloring (BraidSaddleConnectivity.graph (r.set i.val (row.1, !row.2))) (color t) := by
    rw [← targetRows]
    exact colored t
  have keepsMark := (BraidSaddleConnectivity.saddle_degree_and_mark r
    (rowAt_spec word s.1.bits i) (colored s) coloredTarget (mem_edge_saddle i member)).2
  rw [← color_mark t]
  exact keepsMark mark ((color_mark s).trans marked)

/-- The marked-X part of the unreduced edge is precisely the executable
reduced edge. -/
theorem marked_edge (i : Fin word.length) (s : ConcreteCube.State word) :
    (edge i (s, true)).Perm ((ConcreteCube.edge i s).map fun t => (t, true)) := by
  have markedNodup : ((ConcreteCube.edge i s).map fun t => (t, true)).Nodup :=
    List.pairwise_map.mpr ((ConcreteCube.edge_nodup i s).imp (fun ne eq => ne (congrArg Prod.fst eq)))
  apply (List.perm_ext_iff_of_nodup (edge_nodup i (s, true)) markedNodup).mpr
  intro t
  constructor
  · intro member
    obtain ⟨r, label⟩ := t
    have markTrue := edge_preserves_mark i member rfl
    change label = true at markTrue
    subst label
    refine List.mem_map.mpr ⟨r, (ConcreteCube.mem_edge_iff i s r).mpr ?_, rfl⟩
    simpa only [color_marked, BraidCubeDifferential.leftSource, BraidCubeDifferential.rightSource, atCrossing] using
      (mem_edge_iff i (s, true) (r, true)).mp member
  · intro member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp member
    apply (mem_edge_iff i (s, true) (r, true)).mpr
    simpa only [color_marked, BraidCubeDifferential.leftSource, BraidCubeDifferential.rightSource, atCrossing] using
      (ConcreteCube.mem_edge_iff i s r).mp hr

open SmoothingOrientation FourTailFaces BraidFaceQuotient

private theorem edge_on_face (face : Face n) (corner next : Face.Corner) (saddle : Saddle)
    (i : Fin word.length) (s : State word) (enabled : s.1.bits i = false)
    (currentRows : face.rowsAt corner = orientedRows word s.1.bits)
    (targetRows : face.rowsAt next = orientedRows word (raise s.1.bits i))
    (left : face.tailVertex saddle.left = BraidCubeDifferential.leftSource word i)
    (right : face.tailVertex saddle.right = BraidCubeDifferential.rightSource word i) :
    ((edge i s).map color).Perm (ResolutionLabeling.faceEdge face corner next saddle (color s)) := by
  unfold ResolutionLabeling.faceEdge
  rw [currentRows, targetRows, left, right]
  exact edge_colors i s enabled

private theorem flatMap_perm_of_each (inputs : List α) (f g : α → List β)
    (agree : ∀ a ∈ inputs, (f a).Perm (g a)) : (inputs.flatMap f).Perm (inputs.flatMap g) := by
  induction inputs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    exact (agree a (.head _)).append (ih (fun b hb => agree b (.tail _ hb)))

private theorem path_colors_on_face (face : Face n) (mid : Face.Corner) (enter leave : Saddle)
    (i j : Fin word.length) (s : State word) (different : i ≠ j)
    (hi : s.1.bits i = false) (hj : s.1.bits j = false)
    (startRows : face.rowsAt .start = orientedRows word s.1.bits)
    (midRows : face.rowsAt mid = orientedRows word (raise s.1.bits i))
    (endRows : face.rowsAt .finish = orientedRows word (raise (raise s.1.bits i) j))
    (firstLeft : face.tailVertex enter.left = BraidCubeDifferential.leftSource word i)
    (firstRight : face.tailVertex enter.right = BraidCubeDifferential.rightSource word i)
    (secondLeft : face.tailVertex leave.left = BraidCubeDifferential.leftSource word j)
    (secondRight : face.tailVertex leave.right = BraidCubeDifferential.rightSource word j) :
    (((edge i s).flatMap (edge j)).map color).Perm
      ((ResolutionLabeling.faceEdge face .start mid enter (color s)).flatMap
        (ResolutionLabeling.faceEdge face mid .finish leave)) := by
  let exit := ResolutionLabeling.faceEdge face mid .finish leave
  have localPermutation : ((edge i s).flatMap fun t => (edge j t).map color).Perm
      ((edge i s).flatMap fun t => exit (color t)) := by
    apply flatMap_perm_of_each
    intro t ht
    have bits := ((mem_edge_iff i s t).mp ht).2.1
    have stillDisabled : t.1.bits j = false := by
      rw [bits, ConcreteCube.raise_other _ (Ne.symm different), hj]
    exact edge_on_face face mid .finish leave j t stillDisabled
      (by rw [bits]; exact midRows) (by rw [bits]; exact endRows) secondLeft secondRight
  have initPermutation := edge_on_face face .start mid enter i s hi startRows midRows firstLeft firstRight
  rw [List.map_flatMap]
  exact localPermutation.trans (by
    rw [← List.flatMap_map]
    exact initPermutation.flatMap_right exit)

private theorem path_enhancements (i j : Fin word.length) (s : State word) :
    (((edge i s).flatMap (edge j)).map toEnhancement) =
      (((edge i s).flatMap (edge j)).map color).map
        (fun c => (raise (raise s.1.bits i) j, c)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro t ht
  obtain ⟨mid, stepOne, stepTwo⟩ := List.mem_flatMap.mp ht
  have bitsMid := ((mem_edge_iff i s mid).mp stepOne).2.1
  have bitsFin := ((mem_edge_iff j mid t).mp stepTwo).2.1
  exact Prod.ext (bitsFin.trans (congrArg (fun bits => raise bits j) bitsMid)) rfl

private theorem commute_raises (bits : Fin word.length → Bool) (i j : Fin word.length) :
    raise (raise bits i) j = raise (raise bits j) i := by
  funext k
  by_cases first : k = i <;> by_cases second : k = j <;> simp [raise, first, second]

private theorem face_finish_rows (s : State word) (i j : Fin word.length) (different : i ≠ j)
    (hi : s.1.bits i = false) (hj : s.1.bits j = false) :
    (BraidCubeDifferential.faceAt word s.1.bits i j different).rowsAt .finish =
      orientedRows word (raise (raise s.1.bits i) j) := by
  let face := BraidCubeDifferential.faceAt word s.1.bits i j different
  have atJ : raise s.1.bits i j = s.1.bits j := ConcreteCube.raise_other _ (Ne.symm different)
  have sameSmoothing : atCrossing word (raise s.1.bits i) j = atCrossing word s.1.bits j := by
    unfold atCrossing
    rw [atJ]
  change face.rowsAt .finish = BraidCubeDifferential.rows word (CubeSigns.raise (raise s.1.bits i) j)
  rw [BraidCubeDifferential.rows_raise word (raise s.1.bits i) j (atJ.trans hj)]
  change face.rowsAt .finish =
    (BraidCubeDifferential.rows word (CubeSigns.raise s.1.bits i)).set j.val ((atCrossing word (raise s.1.bits i) j).1,
      !(atCrossing word (raise s.1.bits i) j).2)
  rw [sameSmoothing, BraidCubeDifferential.rows_raise word s.1.bits i hi]
  rfl

/-- Every unreduced square commutes with multiplicity. -/
theorem edge_face (s : State word) {i j : Fin word.length} (different : i ≠ j)
    (hi : s.1.bits i = false) (hj : s.1.bits j = false) :
    ((edge i s).flatMap (edge j)).Perm ((edge j s).flatMap (edge i)) := by
  let face := BraidCubeDifferential.faceAt word s.1.bits i j different
  have first : face.rowsAt .first = orientedRows word (raise s.1.bits i) :=
    (BraidCubeDifferential.rows_raise word s.1.bits i hi).symm
  have second : face.rowsAt .second = orientedRows word (raise s.1.bits j) :=
    (BraidCubeDifferential.rows_raise word s.1.bits j hj).symm
  have finish := face_finish_rows s i j different hi hj
  have finish' := finish.trans (congrArg (orientedRows word) (commute_raises s.1.bits i j))
  have firstPath := path_colors_on_face face .first .first .second i j s different hi hj rfl
    first finish rfl rfl rfl rfl
  have secondPath := path_colors_on_face face .second .second .first j i s (Ne.symm different) hj hi rfl
    second finish' rfl rfl rfl rfl
  have faces := ResolutionLabeling.uniform_face_commutes face (colored s)
  have colors := firstPath.trans (faces.trans secondPath.symm)
  have same : (((edge i s).flatMap (edge j)).map toEnhancement).Perm
      (((edge j s).flatMap (edge i)).map toEnhancement) := by
    rw [path_enhancements, path_enhancements, commute_raises s.1.bits j i]
    exact colors.map _
  classical
  let decode (a : BraidCubeDifferential.Enhancement word) :=
    if h : ∃ t : State word, toEnhancement t = a then Classical.choose h else s
  have inverse (t : State word) : decode (toEnhancement t) = t := by
    unfold decode
    rw [dite_eq_left ⟨t, rfl⟩]
    exact toEnhancement_injective (Classical.choose_spec (p := fun u => toEnhancement u = toEnhancement t) _)
  simpa only [List.map_map, Function.comp_def, inverse, List.map_id'] using same.map decode

/-- The executable unreduced edge lists satisfy the generic cube laws. -/
def cubeSteps (word : BraidWord n) : CubeDifferential.CubeSteps word.length (State word) where
  bits := fun s => s.1.bits
  edge := edge
  disabled := fun i s h => by simp [edge, h]
  raised := fun i s t h =>
    (congrFun ((mem_edge_iff i s t).mp h).2.1 i).trans (ConcreteCube.raise_same _ _)
  unchanged := fun i j s t different h =>
    (congrFun ((mem_edge_iff i s t).mp h).2.1 j).trans (ConcreteCube.raise_other _ (Ne.symm different))
  face := fun _ _ s different hi hj => edge_face s different hi hj

theorem signed_differential_squared (word : BraidWord n) (s t : State word) :
    (cubeSteps word).signedSquareCoefficient s t = 0 :=
  (cubeSteps word).signed_differential_squared s t

open Pivot Linearization

/-- The unreduced basis has one copy of each reduced state per marked label. -/
def states (word : BraidWord n) : List (State word) := withMarkedLabels (ConcreteCube.states word)

theorem mem_states (s : State word) : s ∈ states word := by
  obtain ⟨reduced, label⟩ := s
  apply List.mem_flatMap.mpr
  exact ⟨reduced, ConcreteCube.mem_states reduced, by cases label <;> simp⟩

theorem states_nodup (word : BraidWord n) : (states word).Nodup :=
  withMarkedLabels_nodup (ConcreteCube.states_nodup word)

theorem states_length (word : BraidWord n) :
    (states word).length = 2 * (ConcreteCube.states word).length := by
  unfold states withMarkedLabels
  induction ConcreteCube.states word with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    omega

def differential (w : BraidWord n) : State w → List (State w) := (cubeSteps w).differential

/-- The executable unreduced Khovanov differential over F₂. -/
def complex (w : BraidWord n) : Complex (State w) :=
  Linearization.complex (states w) (states_nodup w) mem_states (differential w)
    ((cubeSteps w).differential_squared_mod_two)

theorem marked_differential (s : ConcreteCube.State word) :
    (differential word (s, true)).Perm ((LinearizedCube.differential word s).map fun t => (t, true)) := by
  change ((List.finRange word.length).flatMap fun i => edge i (s, true)).Perm
    (((List.finRange word.length).flatMap fun i => ConcreteCube.edge i s).map fun t => (t, true))
  rw [List.map_flatMap]
  exact flatMap_perm_of_each _ _ _ (fun i _ => marked_edge i s)

private theorem marked_coefficient (s : ConcreteCube.State word) (t : State word) :
    coefficient (differential word (s, true)) t =
      (t.2 && coefficient (LinearizedCube.differential word s) t.1) := by
  unfold coefficient
  rw [sum_perm (marked_differential s), sum_map_eq, ← sum_and_left]
  apply sum_congr
  intro r _
  obtain ⟨target, label⟩ := t
  cases label <;> exact Bool.eq_iff_iff.mpr (by simp [beq_iff_eq])

/-- Include the marked-X subcomplex into the unreduced complex. -/
def includeVector (v : Vector (ConcreteCube.State word)) : Vector (State word) :=
  fun t => t.2 && v t.1

theorem include_chain (v : Vector (ConcreteCube.State word)) :
    (complex word).d (includeVector v) = includeVector ((LinearizedCube.complex word).d v) := by
  funext t
  change extend (states word) (differential word) (includeVector v) t =
    (t.2 && extend (ConcreteCube.states word) (LinearizedCube.differential word) v t.1)
  simp only [extend, states, withMarkedLabels, sum_flatMap, sum_cons, sum_nil, Bool.xor_false, includeVector,
    Bool.false_and, Bool.true_and, Bool.false_xor, ← sum_and_left]
  apply sum_congr
  intro r _
  rw [marked_coefficient]
  cases t.2 <;> cases v r <;> rfl

/-- The marked-X inclusion induces a map on ordinary homology. -/
def includeHomology (word : BraidWord n) : (LinearizedCube.complex word).Homology → (complex word).Homology :=
  Quotient.lift (fun z => Quotient.mk _ ⟨includeVector z.val, by
    rw [include_chain, z.property]
    funext t
    exact Bool.and_false t.2⟩) (by
    rintro u v ⟨w, boundary⟩
    apply Quotient.sound
    refine ⟨includeVector w, ?_⟩
    change (complex word).d (includeVector w) = add (includeVector u.val) (includeVector v.val)
    rw [include_chain, boundary]
    funext t
    exact Bool.and_xor_distrib_left t.2 (u.val t.1) (v.val t.1))

theorem includeHomology_zero (word : BraidWord n) :
    includeHomology word (LinearizedCube.complex word).zeroClass = (complex word).zeroClass := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext t
  exact Bool.and_false t.2

end Jones.Khovanov.UnreducedCube
