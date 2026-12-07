import Proofs.KhovanovSaddleEnumeration
import Proofs.BraidCubeStates
import Proofs.BraidSaddleGrading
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

private def referenceStates (word : BraidWord n) : List (State word) :=
  (BraidCubeStates.bitVectors word.length).flatMap fun bits =>
    (labelings (closedComponents (rows word bits))).attach.map fun t =>
      ⟨bits, t.val, t.property⟩

private def crossingRow (c : Crossing n) (bit : Bool) : Fin n × Routing :=
  toRouting (c.index, match c.sign with | .positive => bit | .negative => !bit)

private theorem rows_cons_cases (c : Crossing n) (w : BraidWord n) (bit : Bool)
    (bits : Fin w.length → Bool) :
    rows (c :: w) (Fin.cases bit bits) = crossingRow c bit :: rows w bits := by
  rw [rows_cons]
  rfl

private def partialComponents : (word : BraidWord n) → Nat → Components →
    List ((Fin word.length → Bool) × Components)
  | [], _, components => [(Fin.elim0, components)]
  | c :: w, row, components =>
    let next (bit : Bool) :=
      let (index,routing) := crossingRow c bit
      partialComponents w (row+1) ((rowEdges row index routing).foldl joinComponents components)
    (List.zipWith (fun off on =>
      [(Fin.cases false off.1, off.2), (Fin.cases true on.1, on.2)]) (next false) (next true)).flatten

private theorem partialComponents_eq (word : BraidWord n) (row : Nat) (components : Components) :
    partialComponents word row components = (BraidCubeStates.bitVectors word.length).map fun bits =>
      (bits, (((rows word bits).zipIdx row).flatMap fun ((index,routing), r) => rowEdges r index routing)
        |>.foldl joinComponents components) := by
  induction word generalizing row components with
  | nil => rfl
  | cons c w ih =>
    simp only [partialComponents, List.length_cons, BraidCubeStates.bitVectors]
    rw [List.map_flatMap]
    simp only [ih, List.zipWith_map, List.zipWith_self, List.map_cons, List.map_nil,
      rows_cons_cases, List.zipIdx_cons, List.flatMap_cons, List.foldl_append]
    rfl

/-- Compute the closed component partitions in reference cube order. -/
def resolutionComponents (word : BraidWord n) : List ((Fin word.length → Bool) × Components) :=
  let initial := singletons (closedVertices n word.length)
  let closure := (List.range (n+1)).map fun col => ((word.length,col),(0,col))
  (partialComponents word 0 initial).map fun (bits,components) =>
    (bits, closure.foldl joinComponents components)

theorem resolutionComponents_eq (word : BraidWord n) :
    resolutionComponents word = (BraidCubeStates.bitVectors word.length).map fun bits =>
      (bits, closedComponents (rows word bits)) := by
  simp only [resolutionComponents, partialComponents_eq, List.map_map, Function.comp_def,
    closedComponents, closedEdges, List.foldl_append, rows, orientedRows, List.length_map,
    List.length_ofFn]

private def statesFromComponents (word : BraidWord n)
    (resolutions : List ((Fin word.length → Bool) × Components))
    (correct : ∀ bits components, (bits,components) ∈ resolutions →
      components = closedComponents (rows word bits)) : List (State word) :=
  resolutions.attach.flatMap fun entry =>
    (labelings entry.val.2).attach.map fun t =>
      ⟨entry.val.1, t.val, correct _ _ entry.property ▸ t.property⟩

/-- Enumerate enhanced states while sharing the component fold for common
smoothing prefixes. The order agrees with the reference cube coordinates. -/
def states (word : BraidWord n) : List (State word) :=
  statesFromComponents word (resolutionComponents word) (by
    intro bits components member
    rw [resolutionComponents_eq] at member
    obtain ⟨code,_,equal⟩ := List.mem_map.mp member
    exact (congrArg Prod.snd equal).symm.trans (congrArg (fun x => closedComponents (rows word x))
      (congrArg Prod.fst equal)))

private theorem states_eq_reference (word : BraidWord n) : states word = referenceStates word := by
  have compare (resolutions : List ((Fin word.length → Bool) × Components))
      (correct : ∀ bits components, (bits,components) ∈ resolutions →
        components = closedComponents (rows word bits))
      (same : resolutions = (BraidCubeStates.bitVectors word.length).map fun bits =>
        (bits, closedComponents (rows word bits))) :
      statesFromComponents word resolutions correct = referenceStates word := by
    subst resolutions
    unfold statesFromComponents referenceStates
    rw [List.attach_map, List.flatMap_map]
    conv => rhs; rw [← List.unattach_attach (l := BraidCubeStates.bitVectors word.length), List.flatMap_unattach]
    congr 1
  exact compare _ _ (resolutionComponents_eq word)

/-- The shared enumeration lists the same states as the explicit fiber
over each bit vector, in cube order. -/
theorem states_eq_flatMap (word : BraidWord n) :
    states word = (BraidCubeStates.bitVectors word.length).flatMap fun bits =>
      (labelings (closedComponents (rows word bits))).attach.map fun t =>
        ⟨bits, t.val, t.property⟩ :=
  states_eq_reference word

/-- Enumerate the enhanced states of one resolution. -/
def statesAtResolution (word : BraidWord n) (bits : Fin word.length → Bool) : List (State word) :=
  (labelings (closedComponents (rows word bits))).attach.map fun t => ⟨bits,t.val,t.property⟩

/-- The enumeration is the concatenation of the resolution fibers, in cube order. -/
theorem states_eq_flatMap_statesAtResolution (word : BraidWord n) :
    states word = (BraidCubeStates.bitVectors word.length).flatMap (statesAtResolution word) :=
  states_eq_flatMap word

theorem mem_states {word : BraidWord n} (s : State word) : s ∈ states word :=
  states_eq_reference word ▸
    List.mem_flatMap.mpr ⟨s.bits, BraidCubeStates.mem_bitVectors _ _, List.mem_map.mpr
      ⟨⟨s.labels, s.valid⟩, List.mem_attach _ _, rfl⟩⟩

theorem states_nodup (word : BraidWord n) : (states word).Nodup := by
  rw [states_eq_reference, referenceStates, List.Nodup, List.pairwise_flatMap]
  constructor
  · intro bits _
    let ls := labelings (closedComponents (rows word bits))
    have nd : (ls.attach.map Subtype.val).Nodup := by
      rw [show (ls.attach.map Subtype.val) = ls from
        (List.attach_map_val (f := id) (l := ls)).trans (List.map_id _)]
      exact labelings_nodup _
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (List.pairwise_map.mp nd)
    intro a b ne eq
    exact ne (congrArg State.labels eq)
  · refine (BraidCubeStates.bitVectors_nodup _).imp ?_
    intro a b ne x hx y hy eq
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg State.bits eq)

theorem stateGenerators_perm (b : Braid) :
    ((states b.word).map State.generator).Perm (generators b) := by
  have nd : ((states b.word).map State.generator).Nodup :=
    List.pairwise_map.mpr ((states_nodup _).imp
      fun ne eq => ne (State.generator_injective eq))
  apply (List.perm_ext_iff_of_nodup nd (generators_nodup b)).mpr
  intro g
  constructor
  · intro h
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
    exact State.generator_mem b s
  · intro h
    obtain ⟨s, rfl⟩ := State.exists_generator b h
    exact List.mem_map.mpr ⟨s, mem_states s, rfl⟩

theorem states_euler (b : Braid) (q : Int) :
    rankEulerCoefficient ((states b.word).map State.bidegree) q = reducedChainEulerCoefficient b q := by
  have p := (stateGenerators_perm b).map (Generator.bidegree b.word)
  simp only [List.map_map, Function.comp_def, State.generator_bidegree] at p
  rw [← gradedBasis_euler b q]
  unfold rankEulerCoefficient parityRank
  rw [p.countP_eq, p.countP_eq]
  rfl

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

theorem edge_nodup {word : BraidWord n} (i : Fin word.length) (s : State word) :
    (edge i s).Nodup := by
  unfold edge
  split
  · simp
  · have hn : (outputs i s).Nodup := (labelings_nodup _).filter _
    have nd : ((outputs i s).attach.map Subtype.val).Nodup := by
      rw [show (outputs i s).attach.map Subtype.val = outputs i s from
        (List.attach_map_val (f := id) (l := outputs i s)).trans (List.map_id _)]
      exact hn
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp ?_ (List.pairwise_map.mp nd)
    intro a b ne eq
    exact ne (congrArg State.labels eq)

theorem mem_edge_iff {word : BraidWord n} (i : Fin word.length) (s t : State word) :
    t ∈ edge i s ↔ s.bits i = false ∧ t.bits = raise s.bits i ∧
      allowed (rows word s.bits) (source i.val (atCrossing word s.bits i).1.val)
        (source i.val ((atCrossing word s.bits i).1.val + 1)) s.color t.color = true := by
  cases h : s.bits i
  · rw [edge, ite_eq_right (by simp [h])]
    constructor
    · intro ht
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨rfl, rfl, (List.mem_filter.mp a.property).2⟩
    · rintro ⟨_, bits, rule⟩
      have valid : t.labels ∈ labelings (closedComponents (rows word (raise s.bits i))) :=
        bits ▸ t.valid
      have hLabels : t.labels ∈ outputs i s := List.mem_filter.mpr ⟨valid, rule⟩
      refine List.mem_map.mpr ⟨⟨t.labels, hLabels⟩, List.mem_attach _ _, ?_⟩
      apply State.ext_by_bits_color bits.symm
      rfl
  · simp [edge, h]

private theorem target_bits {word : BraidWord n} (i : Fin word.length)
    {s t : State word} (ht : t ∈ edge i s) : t.bits = raise s.bits i :=
  ((mem_edge_iff i s t).mp ht).2.1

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

theorem codeHeight_raise {m : Nat} (bits : Fin m → Bool) (i : Fin m) (enabled : bits i = false) :
    codeHeight (raise bits i) = codeHeight bits + 1 := by
  rw [codeHeight, ofFn_raise, List.countP_set (by simp), List.getElem_ofFn]
  simp [enabled, codeHeight]

theorem edge_height {word : BraidWord n} (i : Fin word.length) {s t : State word}
    (ht : t ∈ edge i s) : t.height = s.height + 1 := by
  obtain ⟨enabled, bits, _⟩ := (mem_edge_iff i s t).mp ht
  change codeHeight t.bits = codeHeight s.bits + 1
  rw [bits, codeHeight_raise _ _ enabled]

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


variable {word : BraidWord n}

namespace State

def toEnhancement (s : State word) : BraidCubeDifferential.Enhancement word :=
  (s.bits, s.color)

theorem toEnhancement_valid (s : State word) :
    BraidCubeDifferential.Valid word s.toEnhancement :=
  ⟨s.colored, s.marked, s.padding⟩

theorem toEnhancement_injective : Function.Injective (toEnhancement (word := word)) := by
  intro s t same
  exact ext_by_bits_color (congrArg Prod.fst same) (congrArg Prod.snd same)

private def ofEnhancement (fallback : State word) (x : BraidCubeDifferential.Enhancement word) :
    State word :=
  let labels := readColor (closedComponents (rows word x.1)) x.2
  if valid : labels ∈ labelings (closedComponents (rows word x.1)) then ⟨x.1, labels, valid⟩
  else fallback

theorem toEnhancement_surjective_valid (x : BraidCubeDifferential.Enhancement word)
    (valid : BraidCubeDifferential.Valid word x) :
    ∃ s : State word, s.toEnhancement = x := by
  let l := readColor (closedComponents (rows word x.1)) x.2
  have connected : ∀ {a b}, Connected (closedEdges (rows word x.1)) a b → x.2 a = x.2 b :=
    fun path => valid.1 path
  have present := readColor_mem (rows word x.1) connected valid.2.1
  refine ⟨⟨x.1, l, present⟩, Prod.ext rfl ?_⟩
  exact vertexColor_readColor _ connected valid.2.1 (by simpa [rows] using valid.2.2)

private theorem ofEnhancement_toEnhancement (fallback s : State word) :
    ofEnhancement fallback s.toEnhancement = s := by
  have he : readColor (closedComponents (rows word s.bits)) s.color = s.labels :=
    readColor_vertexColor _ s.valid
  unfold ofEnhancement
  simp only [toEnhancement, he, s.valid, dite_true]

end State

theorem leftSource_mem (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) :
    BraidCubeDifferential.leftSource word i ∈ closedVertices n (rows word bits).length := by
  have hr := i.isLt
  have hc := word[i.val].index.isLt
  simp only [rows, List.length_map, orientedRows_length, BraidCubeDifferential.leftSource,
    mem_closedVertices, source]
  split <;> (constructor <;> dsimp <;> omega)

theorem rightSource_mem (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) :
    BraidCubeDifferential.rightSource word i ∈ closedVertices n (rows word bits).length := by
  have hr := i.isLt
  have hc := word[i.val].index.isLt
  simp only [rows, List.length_map, orientedRows_length, BraidCubeDifferential.rightSource,
    mem_closedVertices, source]
  split <;> (constructor <;> dsimp <;> omega)

/-- Encoding the executable outputs gives the reference outputs with the
same multiplicity at each enhancement. -/
theorem toEnhancement_edge (i : Fin word.length) (s : State word) :
    ((edge i s).map State.toEnhancement).Perm
      (BraidCubeDifferential.edge word i s.toEnhancement) := by
  classical
  by_cases enabled : s.bits i = false
  · have disabled : ¬s.bits i = true := by simp [enabled]
    have targetTable :
        (edge i s).map State.toEnhancement =
          ((edge i s).map State.color).map (fun c => (raise s.bits i, c)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro t ht
      exact Prod.ext (target_bits i ht) rfl
    rw [targetTable, edge_colors i s enabled]
    unfold BraidCubeDifferential.edge
    change List.Perm _ (if s.bits i = true then [] else if BraidCubeDifferential.Valid word
      s.toEnhancement then _ else [])
    rw [ite_eq_right disabled, ite_eq_left s.toEnhancement_valid]
    apply List.Perm.map
    exact edgeColors_perm_markedSaddleImages (rows word s.bits) (rows word (raise s.bits i))
      (leftSource_mem word s.bits i) (rightSource_mem word s.bits i)
      (by simp [rows]) (by simpa [rows] using s.padding)
  · have h : s.bits i = true := by cases hb : s.bits i <;> simp_all
    simp [edge, BraidCubeDifferential.edge, State.toEnhancement, h]

theorem labelDegree_of_circleWeight (s : State word) :
    labelDegree s.labels = BraidSaddleConnectivity.circleWeight (orientedRows word s.bits) s.color + 1 := by
  have hr := congrArg (fun l : Labeling => l.countP Prod.snd)
    (readColor_vertexColor (rows word s.bits) s.valid)
  simp only [readColor, List.countP_map, Function.comp_def, mark] at hr
  rw [labelDegree_eq_of_resolution (rows word s.bits) s.valid,
    BraidSaddleConnectivity.circleWeight, ResolutionLabelDegree.totalWeight_eq_count]
  change _ = ((closedComponents (rows word s.bits)).length : Int) -
    2 * (closedComponents (rows word s.bits)).countP (fun c => vertexColor s.labels (c.headD (0, 0))) + 1
  rw [closedComponents_length, hr]
  omega

theorem edge_preserves_quantum_degree (i : Fin word.length) {s t : State word}
    (ht : t ∈ edge i s) : t.bidegree.2 = s.bidegree.2 := by
  have href := (toEnhancement_edge i s).mem_iff.mp
    (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have enabled := (BraidCubeDifferential.edge_raises word i href).1
  have hBits := target_bits i ht
  have outputMem : t.color ∈ (edge i s).map State.color := List.mem_map.mpr ⟨t, ht, rfl⟩
  rw [edge_colors i s enabled] at outputMem
  have ha := ((mem_edgeColors_iff _ _ (leftSource_mem word s.bits i)
    (rightSource_mem word s.bits i) (by simp [rows]) (by simpa [rows] using s.padding)).mp outputMem).2.2
  let r := orientedRows word s.bits
  let crossing := atCrossing word s.bits i
  have hToggle : orientedRows word (raise s.bits i) = r.set i.val (crossing.1, !crossing.2) :=
    BraidCubeDifferential.rows_raise word s.bits i enabled
  have targetRows : orientedRows word t.bits = r.set i.val (crossing.1, !crossing.2) := by
    rw [hBits]
    exact hToggle
  have colored : Coloring (BraidSaddleConnectivity.graph (r.set i.val (crossing.1, !crossing.2)))
      t.color := by
    rw [← targetRows]
    exact t.colored
  change BraidFaceQuotient.SaddleAllowed (BraidSaddleConnectivity.graph r)
    (source i.val crossing.1.val) (source i.val (crossing.1.val + 1)) s.color t.color at ha
  have weight := (BraidSaddleConnectivity.saddle_degree_and_mark r
    (rowAt_spec word s.bits i) s.colored colored ha).1
  change BraidSaddleConnectivity.circleWeight (r.set i.val (crossing.1, !crossing.2)) t.color + 1 =
    BraidSaddleConnectivity.circleWeight (orientedRows word s.bits) s.color at weight
  rw [← targetRows] at weight
  have hLabel : labelDegree t.labels + 1 = labelDegree s.labels := by
    rw [labelDegree_of_circleWeight, labelDegree_of_circleWeight]
    omega
  have hom := edge_raises_homological_degree i ht
  change homologicalDegree word t.height = homologicalDegree word s.height + 1 at hom
  change quantumShift word t.height + labelDegree t.labels =
    quantumShift word s.height + labelDegree s.labels
  unfold quantumShift
  omega

/-- Every nonzero coefficient of the concrete differential has bidegree
change `(1, 0)`. -/
theorem edge_bidegree (i : Fin word.length) {s t : State word} (ht : t ∈ edge i s) :
    t.bidegree = (s.bidegree.1 + 1, s.bidegree.2) :=
  Prod.ext (edge_raises_homological_degree i ht) (edge_preserves_quantum_degree i ht)

private theorem toEnhancement_path (i j : Fin word.length) (s : State word) :
    (((edge i s).flatMap (edge j)).map State.toEnhancement).Perm
      ((BraidCubeDifferential.edge word i s.toEnhancement).flatMap
        (BraidCubeDifferential.edge word j)) := by
  rw [List.map_flatMap]
  have first := (toEnhancement_edge i s).flatMap_right (BraidCubeDifferential.edge word j)
  rw [List.flatMap_map] at first
  refine List.Perm.trans ?_ first
  generalize edge i s = targets
  induction targets with
  | nil => rfl
  | cons t rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (toEnhancement_edge j t).append ih

/-- The executable edge inherits the face law of the reference differential. -/
theorem edge_face (s : State word) {i j : Fin word.length}
    (ne : i ≠ j) (hi : s.bits i = false) (hj : s.bits j = false) :
    ((edge i s).flatMap (edge j)).Perm ((edge j s).flatMap (edge i)) := by
  have refFace := BraidCubeDifferential.braid_face word i j s.toEnhancement ne hi hj
  have h := (toEnhancement_path i j s).trans (refFace.trans (toEnhancement_path j i s).symm)
  have decoded := h.map (State.ofEnhancement s)
  simpa only [List.map_map, Function.comp_def, State.ofEnhancement_toEnhancement, List.map_id'] using decoded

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
