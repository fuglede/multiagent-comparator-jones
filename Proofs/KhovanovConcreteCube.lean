import Proofs.KhovanovSaddleEnumeration
import Proofs.CubeDifferential
import Init.Data.List.Nat.Count

namespace Jones.Khovanov.ConcreteCube

open ComponentGraph ResolutionComponents SmoothingOrientation
open ChainBasis FourTailFaces SaddleEnumeration CubeDifferential CutPermutation

variable {n : Nat}

def atCrossing (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) : SmoothRow n :=
  let c := word[i.val]
  (c.index, match c.sign with
    | .positive => bits i
    | .negative => !(bits i))

def orientedRows (word : BraidWord n) (bits : Fin word.length → Bool) : List (SmoothRow n) :=
  List.ofFn (atCrossing word bits)

def rows (word : BraidWord n) (bits : Fin word.length → Bool) : ResolvedRows n :=
  (orientedRows word bits).map toRouting

def codeHeight {m : Nat} (bits : Fin m → Bool) : Nat := (List.ofFn bits).countP id

private theorem rows_cons (c : Crossing n) (word : BraidWord n)
    (bits : Fin (c :: word).length → Bool) :
    rows (c :: word) bits =
      toRouting (atCrossing (c :: word) bits 0) :: rows word (fun i => bits i.succ) := by
  simp only [rows, orientedRows, List.ofFn_succ, List.map_cons]
  rfl

private theorem codeHeight_succ {m : Nat} (bits : Fin (m + 1) → Bool) :
    codeHeight bits = codeHeight (fun i => bits i.succ) + (if bits 0 then 1 else 0) := by
  rw [codeHeight, List.ofFn_succ, List.countP_cons]
  rfl

/-- Reading a Boolean cube coordinate yields precisely a state in the
resolution list used by the Euler theorem. -/
theorem rows_codeHeight_mem_cubeStates (word : BraidWord n) (bits : Fin word.length → Bool) :
    (rows word bits, codeHeight bits) ∈ cubeStates word := by
  induction word with
  | nil => simp [rows, orientedRows, cubeStates, codeHeight]
  | cons c word ih =>
    let tail : Fin word.length → Bool := fun i => bits i.succ
    rw [cubeStates]
    refine List.mem_flatMap.mpr ⟨(rows word tail, codeHeight tail), ih tail, ?_⟩
    rw [rows_cons, codeHeight_succ]
    cases h : bits 0 <;> cases hs : c.sign <;>
      simp [atCrossing, toRouting, h, hs, tail]

/-- Every state in the Euler list is obtained from a Boolean cube coordinate. -/
theorem cubeState_has_code (word : BraidWord n) {state : ResolvedRows n × Nat}
    (mem : state ∈ cubeStates word) :
    ∃ bits : Fin word.length → Bool, (rows word bits, codeHeight bits) = state := by
  induction word generalizing state with
  | nil =>
    have h : state = ([], 0) := by simpa [cubeStates] using mem
    exact ⟨Fin.elim0, by simp [h, rows, orientedRows, codeHeight]⟩
  | cons c word ih =>
    rw [cubeStates] at mem
    obtain ⟨⟨tail, h⟩, hTail, hCord⟩ := List.mem_flatMap.mp mem
    obtain ⟨bits, eq⟩ := ih hTail
    have ht := congrArg Prod.fst eq
    have hh := congrArg Prod.snd eq
    have build (x : Bool) :
        (rows (c :: word) (Fin.cases x bits), codeHeight (Fin.cases x bits)) =
          (toRouting (atCrossing (c :: word) (Fin.cases x bits) 0) :: tail,
            h + (if x then 1 else 0)) := by
      rw [rows_cons, codeHeight_succ]
      simp only [Fin.cases_succ, Fin.cases_zero]
      exact Prod.ext (congrArg (fun r => _ :: r) ht) (congrArg (· + _) hh)
    cases hs : c.sign <;>
      simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at hCord <;>
      rcases hCord with rfl | rfl
    · exact ⟨_, by simpa [atCrossing, toRouting, hs] using build false⟩
    · exact ⟨_, by simpa [atCrossing, toRouting, hs] using build true⟩
    · exact ⟨_, by simpa [atCrossing, toRouting, hs] using build false⟩
    · exact ⟨_, by simpa [atCrossing, toRouting, hs] using build true⟩

@[simp] theorem orientedRows_length (word : BraidWord n) (bits : Fin word.length → Bool) :
    (orientedRows word bits).length = word.length :=
  List.length_ofFn

theorem rowAt_spec (word : BraidWord n) (bits : Fin word.length → Bool) (i : Fin word.length) :
    (orientedRows word bits)[i.val]? = some (atCrossing word bits i) := by
  apply List.getElem?_eq_some_iff.mpr
  refine ⟨by simp, ?_⟩
  exact List.getElem_ofFn _

theorem rows_injective (word : BraidWord n) :
    Function.Injective (rows word) := by
  intro left right same
  funext i
  have localEq := congrArg (fun (l : ResolvedRows n) => l[i.val]?) same
  simp only [rows, List.getElem?_map, rowAt_spec, Option.map_some, Option.some.injEq] at localEq
  have route := congrArg Prod.snd localEq
  cases h₁ : left i <;> cases h₂ : right i <;> cases hs : (word[i.val]).sign <;>
    simp_all [atCrossing, toRouting]

def raise {m : Nat} (bits : Fin m → Bool) (i : Fin m) (j : Fin m) : Bool :=
  if j = i then true else bits j

@[simp] theorem raise_same {m : Nat} (bits : Fin m → Bool) (i : Fin m) :
    raise bits i i = true := by simp [raise]

theorem raise_other {m : Nat} (bits : Fin m → Bool) {i j : Fin m} (ne : j ≠ i) :
    raise bits i j = bits j := by simp [raise, ne]

theorem raise_comm {m : Nat} (bits : Fin m → Bool) (i j : Fin m) :
    raise (raise bits i) j = raise (raise bits j) i := by
  funext k
  by_cases hi : k = i <;> by_cases hj : k = j <;> simp [raise, hi, hj]

theorem orientedRows_raise (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) (enabled : bits i = false) :
    orientedRows word (raise bits i) =
      (orientedRows word bits).set i.val ((atCrossing word bits i).1, !(atCrossing word bits i).2) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_set]
  simp only [orientedRows, List.getElem_ofFn]
  split
  · rename_i h
    subst j
    simp only [atCrossing, raise_same, enabled]
    cases (word[i.val]).sign <;> rfl
  · rename_i h
    have ne : (⟨j, by simpa using hj⟩ : Fin word.length) ≠ i := fun e => h (congrArg Fin.val e).symm
    simp [atCrossing, raise_other _ ne]

/-- A cube basis element consists of its crossing choices and a valid
enhancement of the resulting closed smoothing graph. -/
structure State (word : BraidWord n) where
  bits : Fin word.length → Bool
  labels : Labeling
  valid : labels ∈ labelings (closedComponents (rows word bits))

namespace State

variable {word : BraidWord n}

def color (s : State word) : Vertex → Bool := vertexColor s.labels

theorem colored (s : State word) : Coloring (closedEdges (rows word s.bits)) s.color :=
  fun ⦃_ _⦄ path => vertexColor_constant _ s.valid path

theorem marked (s : State word) : s.color mark = true :=
  vertexColor_mark _ s.valid

theorem padding (s : State word) : ∀ x ∉ closedVertices n word.length, s.color x = false := by
  intro x hx
  exact vertexColor_outside _ s.valid (by simpa [rows] using hx)

theorem ext_by_bits_color {s t : State word} (hBits : s.bits = t.bits) (hColor : s.color = t.color) :
    s = t := by
  have hS := readColor_vertexColor _ s.valid
  have hT := readColor_vertexColor _ t.valid
  change readColor _ s.color = s.labels at hS
  have hLabels : s.labels = t.labels := by
    rw [← hS, hBits, hColor]
    exact hT
  cases s
  cases t
  cases hBits
  cases hLabels
  rfl

instance : BEq (State word) where
  beq s t := (List.ofFn s.bits == List.ofFn t.bits) && (s.labels == t.labels)

instance : LawfulBEq (State word) where
  rfl := by intro s; change ((List.ofFn s.bits == _) && (s.labels == _)) = true; simp
  eq_of_beq := by
    intro s t h
    change ((List.ofFn s.bits == List.ofFn t.bits) && (s.labels == t.labels)) = true at h
    obtain ⟨bits, labels⟩ := Bool.and_eq_true_iff.mp h
    have hBits := beq_iff_eq.mp bits
    apply ext_by_bits_color
    · funext i
      have atI := congrArg (fun l : List Bool => l[i.val]?) hBits
      have h (f : Fin word.length → Bool) : (List.ofFn f)[i.val]? = some (f i) :=
        List.getElem?_eq_some_iff.mpr ⟨by simp, List.getElem_ofFn _⟩
      simpa only [h, Option.some.injEq] using atI
    · change vertexColor s.labels = vertexColor t.labels
      rw [beq_iff_eq.mp labels]

def height (s : State word) : Nat := codeHeight s.bits

def bidegree (s : State word) : Int × Int :=
  (homologicalDegree word s.height, quantumShift word s.height + labelDegree s.labels)

def generator (s : State word) : Generator n := ⟨rows word s.bits, s.height, s.labels⟩

theorem generator_mem (b : Braid) (s : State b.word) : s.generator ∈ generators b :=
  (mem_generators_iff b s.generator).mpr ⟨rows_codeHeight_mem_cubeStates b.word s.bits, s.valid⟩

theorem generator_bidegree (s : State word) : s.generator.bidegree word = s.bidegree := rfl

theorem generator_injective : Function.Injective (generator (word := word)) := by
  intro s t same
  apply ext_by_bits_color
  · exact rows_injective word (congrArg Generator.rows same)
  · exact congrArg vertexColor (congrArg Generator.labels same)

theorem exists_generator (b : Braid) {g : Generator b.gaps} (h : g ∈ generators b) :
    ∃ s : State b.word, s.generator = g := by
  obtain ⟨hs, hl⟩ := (mem_generators_iff b g).mp h
  obtain ⟨bits, map⟩ := cubeState_has_code b.word hs
  have hr : rows b.word bits = g.rows := congrArg Prod.fst map
  have hh : codeHeight bits = g.height := congrArg Prod.snd map
  have valid : g.labels ∈ labelings (closedComponents (rows b.word bits)) := hr ▸ hl
  refine ⟨⟨bits, g.labels, valid⟩, ?_⟩
  cases g
  simp_all [generator, height]

end State

private def outputs {word : BraidWord n} (i : Fin word.length) (s : State word) : List Labeling :=
  let j := (atCrossing word s.bits i).1.val
  edgeLabels (rows word s.bits) (rows word (raise s.bits i))
    (source i.val j) (source i.val (j + 1)) s.color

/-- All enhanced targets for one uphill edge, in the order of the finite
circle-labeling enumeration. -/
def edge {word : BraidWord n} (i : Fin word.length) (s : State word) : List (State word) :=
  if s.bits i then []
  else (outputs i s).attach.map fun t =>
    ⟨raise s.bits i, t.val, (List.mem_filter.mp t.property).1⟩

private theorem target_bits {word : BraidWord n} (i : Fin word.length)
    {s t : State word} (ht : t ∈ edge i s) : t.bits = raise s.bits i := by
  by_cases h : s.bits i = true
  · simp [edge, h] at ht
  · rw [edge, ite_eq_right h] at ht
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
    rfl

private theorem ofFn_raise {m : Nat} (bits : Fin m → Bool) (i : Fin m) :
    List.ofFn (raise bits i) = (List.ofFn bits).set i.val true := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_set, List.getElem_ofFn, List.getElem_ofFn]
  by_cases h : i.val = j
  · subst j
    simp
  · have ne : (⟨j, by simpa using hj⟩ : Fin m) ≠ i := fun e => h (congrArg Fin.val e).symm
    simp [h, raise_other _ ne]

theorem edge_height {word : BraidWord n} (i : Fin word.length) {s t : State word}
    (ht : t ∈ edge i s) : t.height = s.height + 1 := by
  by_cases hi : s.bits i = true
  · simp [edge, hi] at ht
  · have hFalse : s.bits i = false := Bool.eq_false_iff.mpr hi
    unfold State.height codeHeight
    rw [target_bits i ht, ofFn_raise, List.countP_set (by simp), List.getElem_ofFn]
    simp [hFalse]

theorem edge_raises_homological_degree {word : BraidWord n} (i : Fin word.length) {s t : State word}
    (ht : t ∈ edge i s) : t.bidegree.1 = s.bidegree.1 + 1 := by
  change homologicalDegree word t.height = homologicalDegree word s.height + 1
  rw [edge_height i ht]
  unfold homologicalDegree
  omega

theorem edge_colors {word : BraidWord n} (i : Fin word.length) (s : State word)
    (enabled : s.bits i = false) :
    (edge i s).map State.color =
      edgeColors (rows word s.bits) (rows word (raise s.bits i))
        (source i.val (atCrossing word s.bits i).1.val)
        (source i.val ((atCrossing word s.bits i).1.val + 1)) s.color := by
  simp only [edge, enabled, Bool.false_eq_true, ite_false, List.map_map,
    Function.comp_def, State.color, List.attach_map_val, outputs, edgeColors]

open BraidFaceQuotient SaddleEnumeration.Face

private def cubeFace {word : BraidWord n} (bits : Fin word.length → Bool)
    (i j : Fin word.length) (ne : i ≠ j) : Face n where
  rows := orientedRows word bits
  firstRow := i.val
  secondRow := j.val
  firstIndex := (atCrossing word bits i).1
  secondIndex := (atCrossing word bits j).1
  firstBit := (atCrossing word bits i).2
  secondBit := (atCrossing word bits j).2
  rows_ne := fun h => ne (Fin.ext h)
  first_spec := rowAt_spec word bits i
  second_spec := rowAt_spec word bits j

private theorem atCrossing_index_raise (word : BraidWord n) (bits : Fin word.length → Bool)
    (i j : Fin word.length) :
    (atCrossing word (raise bits i) j).1 = (atCrossing word bits j).1 := rfl

private theorem atCrossing_other_raise (word : BraidWord n) (bits : Fin word.length → Bool)
    {i j : Fin word.length} (ne : j ≠ i) :
    atCrossing word (raise bits i) j = atCrossing word bits j := by
  simp [atCrossing, raise_other _ ne]

variable {word : BraidWord n}

private theorem firstCorner_eq (bits : Fin word.length → Bool)
    {i j : Fin word.length} (ne : i ≠ j) (hi : bits i = false) :
    (cubeFace bits i j ne).firstCorner = orientedRows word (raise bits i) :=
  (orientedRows_raise word bits i hi).symm

private theorem secondCorner_eq (bits : Fin word.length → Bool)
    {i j : Fin word.length} (ne : i ≠ j) (hj : bits j = false) :
    (cubeFace bits i j ne).secondCorner = orientedRows word (raise bits j) :=
  (orientedRows_raise word bits j hj).symm

private theorem finishCorner_eq (bits : Fin word.length → Bool) {i j : Fin word.length}
    (ne : i ≠ j) (hi : bits i = false) (hj : bits j = false) :
    (cubeFace bits i j ne).finalCorner = orientedRows word (raise (raise bits i) j) := by
  have hj' : raise bits i j = false := (raise_other _ ne.symm).trans hj
  rw [orientedRows_raise word (raise bits i) j hj', atCrossing_other_raise word bits ne.symm]
  change ((cubeFace bits i j ne).firstCorner).set _ _ = _
  rw [firstCorner_eq bits ne hi]
  rfl

private theorem edge_path_first_colors (s : State word) {i j : Fin word.length}
    (ne : i ≠ j) (hi : s.bits i = false) (hj : s.bits j = false) :
    (((edge i s).flatMap (edge j)).map State.color) =
      let f := cubeFace s.bits i j ne
      (faceEdgeColors f .start .first .first s.color).flatMap
        (faceEdgeColors f .first .finish .second) := by
  let f := cubeFace s.bits i j ne
  have first : (edge i s).map State.color = faceEdgeColors f .start .first .first s.color := by
    rw [edge_colors i s hi]
    unfold faceEdgeColors rows
    change _ = edgeColors _ (f.firstCorner.map toRouting) _ _ _
    rw [show f.firstCorner = _ from firstCorner_eq s.bits ne hi]
    rfl
  change _ = (faceEdgeColors f .start .first .first s.color).flatMap _
  rw [← first, List.map_flatMap, List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t ht
  have hBits := target_bits i ht
  have hEnabled : t.bits j = false := by rw [hBits, raise_other _ ne.symm, hj]
  rw [edge_colors j t hEnabled, hBits, atCrossing_index_raise]
  unfold faceEdgeColors rows
  change _ = edgeColors (f.firstCorner.map toRouting) (f.finalCorner.map toRouting) _ _ _
  rw [show f.firstCorner = _ from firstCorner_eq s.bits ne hi,
    show f.finalCorner = _ from finishCorner_eq s.bits ne hi hj]
  rfl

private theorem edge_path_second_colors (s : State word) {i j : Fin word.length}
    (ne : i ≠ j) (hi : s.bits i = false) (hj : s.bits j = false) :
    (((edge j s).flatMap (edge i)).map State.color) =
      let f := cubeFace s.bits i j ne
      (faceEdgeColors f .start .second .second s.color).flatMap
        (faceEdgeColors f .second .finish .first) := by
  let f := cubeFace s.bits i j ne
  have first : (edge j s).map State.color = faceEdgeColors f .start .second .second s.color := by
    rw [edge_colors j s hj]
    unfold faceEdgeColors rows
    change _ = edgeColors _ (f.secondCorner.map toRouting) _ _ _
    rw [show f.secondCorner = _ from secondCorner_eq s.bits ne hj]
    rfl
  change _ = (faceEdgeColors f .start .second .second s.color).flatMap _
  rw [← first, List.map_flatMap, List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t ht
  have hBits := target_bits j ht
  have hEnabled : t.bits i = false := by rw [hBits, raise_other _ ne, hi]
  rw [edge_colors i t hEnabled, hBits, atCrossing_index_raise]
  unfold faceEdgeColors rows
  change _ = edgeColors (f.secondCorner.map toRouting) (f.finalCorner.map toRouting) _ _ _
  rw [show f.secondCorner = _ from secondCorner_eq s.bits ne hj,
    show f.finalCorner = _ from finishCorner_eq s.bits ne hi hj, raise_comm]
  rfl

private theorem path_target_bits (s : State word) {i j : Fin word.length} {t : State word}
    (ht : t ∈ (edge i s).flatMap (edge j)) : t.bits = raise (raise s.bits i) j := by
  obtain ⟨mid, hs, hmid⟩ := List.mem_flatMap.mp ht
  rw [target_bits j hmid, target_bits i hs]

private def readState (fallback : State word) (bits : Fin word.length → Bool) (color : Vertex → Bool) :
    State word :=
  let labels := readColor (closedComponents (rows word bits)) color
  if valid : labels ∈ labelings (closedComponents (rows word bits)) then ⟨bits, labels, valid⟩
  else fallback

private theorem readState_color (fallback s : State word) :
    readState fallback s.bits s.color = s := by
  have he : readColor (closedComponents (rows word s.bits)) s.color = s.labels :=
    readColor_vertexColor _ s.valid
  unfold readState
  simp only [he, s.valid, dite_true]

/-- The two paths agree on the concrete enhanced states, including all
multiplicities arising from a pair of saddles. -/
theorem edge_face (s : State word) {i j : Fin word.length}
    (ne : i ≠ j) (hi : s.bits i = false) (hj : s.bits j = false) :
    ((edge i s).flatMap (edge j)).Perm ((edge j s).flatMap (edge i)) := by
  let f := cubeFace s.bits i j ne
  have hp := edgeColors_face_commutes f s.colored s.marked
    (by simpa only [f, cubeFace, orientedRows_length] using s.padding)
  have hc : (((edge i s).flatMap (edge j)).map State.color).Perm
      (((edge j s).flatMap (edge i)).map State.color) := by
    rw [edge_path_first_colors s ne hi hj, edge_path_second_colors s ne hi hj]
    exact hp
  have decoded := hc.map (readState s (raise (raise s.bits i) j))
  simp only [List.map_map, Function.comp_def] at decoded
  have decode (l : List (State word))
      (bits : ∀ t ∈ l, t.bits = raise (raise s.bits i) j) :
      l.map (fun x => readState s (raise (raise s.bits i) j) x.color) = l := by
    calc
      _ = l.map id := by
        apply List.map_congr_left
        intro t ht
        rw [← bits t ht, readState_color]
        rfl
      _ = l := List.map_id l
  rw [decode _ (fun t ht => path_target_bits s ht),
    decode _ (fun t ht => (path_target_bits s ht).trans (raise_comm s.bits j i))] at decoded
  exact decoded

/-- The reduced braid edge algorithm satisfies the generic cube hypotheses. -/
def cubeSteps (word : BraidWord n) : CubeSteps word.length (State word) where
  bits := State.bits
  edge := edge
  disabled := fun i s h => by simp [edge, h]
  raised := fun i s t h => by rw [target_bits i h, raise_same]
  unchanged := fun i j s t ne h => by rw [target_bits i h, raise_other _ ne.symm]
  face := fun i j s ne hi hj => edge_face s ne hi hj

theorem differential_squared_mod_two (word : BraidWord n) (s t : State word) :
    ((((cubeSteps word).differential s).flatMap (cubeSteps word).differential).count t) % 2 = 0 :=
  (cubeSteps word).differential_squared_mod_two s t

theorem signed_differential_squared (word : BraidWord n) (s t : State word) :
    (cubeSteps word).signedSquareCoefficient s t = 0 :=
  (cubeSteps word).signed_differential_squared s t

end Jones.Khovanov.ConcreteCube
