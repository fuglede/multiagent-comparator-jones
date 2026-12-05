import Proofs.KhovanovParity
import Proofs.ResolutionComponents

/-!
# The reduced braid chain basis

An enhanced resolution labels every component of the actual closed smoothing
graph. The component containing the closure mark has label X and contributes
zero to the reduced quantum degree.
-/

namespace Jones.Khovanov.ChainBasis

open ComponentGraph ResolutionComponents

def mark : Vertex := (0, 0)

abbrev Labeling := List (List Vertex × Bool)

/-- Label X is true and label 1 is false. -/
def labelings : Components → List Labeling
  | [] => [[]]
  | c :: cs =>
    let rest := labelings cs
    let withX := rest.map fun l => (c, true) :: l
    if c.contains mark then withX
    else (rest.map fun l => (c, false) :: l) ++ withX

theorem mem_labelings_iff (cs : Components) (l : Labeling) :
    l ∈ labelings cs ↔ l.map Prod.fst = cs ∧
      ∀ p ∈ l, mark ∈ p.1 → p.2 = true := by
  induction cs generalizing l with
  | nil => cases l <;> simp [labelings]
  | cons c cs ih =>
    cases l with
    | nil => by_cases h : mark ∈ c <;> simp [labelings, h]
    | cons p l =>
      rcases p with ⟨d, x⟩
      cases x <;> by_cases hm : mark ∈ c <;>
        simp [labelings, hm, List.mem_map, ih, and_assoc] <;> grind

theorem labelings_nodup (cs : Components) : (labelings cs).Nodup := by
  induction cs with
  | nil => simp [labelings]
  | cons c cs ih =>
    have nd (x : Bool) : ((labelings cs).map fun l => (c, x) :: l).Nodup :=
      List.pairwise_map.mpr (ih.imp (by simp))
    unfold labelings
    split
    · exact nd true
    · rw [List.nodup_append]
      refine ⟨nd false, nd true, ?_⟩
      intro a ha b hb eq
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hb
      simp at eq

def labelWeight (x : Bool) : Int := if x then -1 else 1

/-- The reduced quantum contribution of the circle labels. -/
def labelDegree (l : Labeling) : Int :=
  (l.map fun (c, x) => if c.contains mark then 0 else labelWeight x).sum

private def freeCount (cs : Components) : Nat := cs.countP fun c => !c.contains mark

private theorem labelings_degree_count (cs : Components) (q : Int) :
    ((labelings cs).countP (fun l => labelDegree l == q) : Int) =
      labelCoefficient (freeCount cs) q := by
  induction cs generalizing q with
  | nil =>
    by_cases h : q = 0
    · subst q
      rfl
    · have h' : (0 : Int) ≠ q := Ne.symm h
      simp [labelings, labelDegree, freeCount, labelCoefficient, oneCoefficient, h, h']
  | cons c cs ih =>
    by_cases hm : mark ∈ c
    · have hd (l : Labeling) : labelDegree ((c, true) :: l) = labelDegree l := by
        simp [labelDegree, hm]
      simpa [labelings, hm, freeCount, hd, List.countP_cons, Function.comp_def] using ih q
    · have hf : freeCount (c :: cs) = freeCount cs + 1 := by
        simp [freeCount, hm]
      simp only [labelings, List.contains_iff_mem, hm, ite_false, List.countP_append,
        Int.natCast_add, List.countP_map, Function.comp_def, hf, labelCoefficient]
      have hWeight (x : Bool) (l : Labeling) :
          (labelDegree ((c, x) :: l) == q) = (labelDegree l == q - labelWeight x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, labelDegree, List.map_cons, List.sum_cons, List.contains_iff_mem,
          hm, ite_false]
        omega
      simp only [hWeight, labelWeight, Bool.false_eq_true, ite_false, ite_true, Int.sub_neg]
      rw [ih, ih]

theorem closedComponents_nodup (rows : ResolvedRows n) :
    (closedComponents rows).Nodup := by
  have hn := (closedComponents_flatten_perm rows).nodup_iff.mpr (closedVertices_nodup _ _)
  refine List.Pairwise.imp_of_mem ?_ (List.pairwise_flatten.mp hn).2
  intro a b ha _ separate eq
  subst b
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil a (closedComponents_nonempty ha)
  exact separate v hv v hv rfl

/-- Exactly one closed circle contains the reduction mark. -/
theorem markedCount_closedComponents (rows : ResolvedRows n) :
    (closedComponents rows).countP (·.contains mark) = 1 := by
  let cs := closedComponents rows
  obtain ⟨c, hc, hm, only⟩ := marked_vertex_unique_block rows
  have hnd := closedComponents_nodup rows
  have onlyMarked : cs.filter (·.contains mark) ⊆ [c] := by
    intro a ha
    obtain ⟨ha', hma⟩ := List.mem_filter.mp ha
    exact List.mem_singleton.mpr (only a ha' (List.contains_iff_mem.mp hma))
  have hc' : c ∈ cs.filter (·.contains mark) :=
    List.mem_filter.mpr ⟨hc, List.contains_iff_mem.mpr hm⟩
  have filteredNodup : (cs.filter (·.contains mark)).Nodup := hnd.filter _
  change cs.countP (·.contains mark) = 1
  rw [List.countP_eq_length_filter]
  exact Nat.le_antisymm (filteredNodup.length_le_of_subset onlyMarked)
    (List.length_pos_of_mem hc')

theorem resolution_degree_count (rows : ResolvedRows n) (q : Int) :
    ((labelings (closedComponents rows)).countP (fun l => labelDegree l == q) : Int) =
      labelCoefficient (componentCount rows - 1) q := by
  rw [labelings_degree_count]
  have h := List.length_eq_countP_add_countP (fun c => c.contains mark)
    (l := closedComponents rows)
  rw [markedCount_closedComponents, closedComponents_length] at h
  have hl : componentCount rows = 1 + freeCount (closedComponents rows) := by
    rw [h, freeCount]
    congr 1
  have hf : freeCount (closedComponents rows) = componentCount rows - 1 := by
    omega
  rw [hf]

/-- Extend circle labels to grid vertices. Vertices outside the grid carry false. -/
def vertexColor (l : Labeling) (v : Vertex) : Bool :=
  l.any fun p => p.1.contains v && p.2

private theorem eq_of_same_circle {l : Labeling} (nd : (l.map Prod.fst).Nodup)
    {p q : List Vertex × Bool} (hp : p ∈ l) (hq : q ∈ l) (he : p.1 = q.1) : p = q := by
  obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.mp hq
  have h : (l.map Prod.fst)[i]'(by simpa using hi) =
      (l.map Prod.fst)[j]'(by simpa using hj) := by
    simpa only [List.getElem_map, hpi, hqj] using he
  have hij := nd.getElem_inj.mp h
  subst j
  exact hpi.symm.trans hqj

theorem vertexColor_of_circle_of_projection (rows : ResolvedRows n) {l : Labeling}
    (hProjection : l.map Prod.fst = closedComponents rows) {p : List Vertex × Bool}
    (hp : p ∈ l) {v : Vertex} (hv : v ∈ p.1) : vertexColor l v = p.2 := by
  have nd : (l.map Prod.fst).Nodup := hProjection ▸ closedComponents_nodup rows
  have hFlat := (closedComponents_flatten_perm rows).nodup_iff.mpr (closedVertices_nodup _ _)
  apply Bool.eq_iff_iff.mpr
  rw [vertexColor, List.any_eq_true]
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨hm, hx⟩ := Bool.and_eq_true_iff.mp h
    have hc (z : List Vertex × Bool) (hz : z ∈ l) : z.1 ∈ closedComponents rows :=
      hProjection ▸ List.mem_map_of_mem hz
    have he := component_eq_of_mem _ hFlat (hc p hp) (hc q hq) hv (List.contains_iff_mem.mp hm)
    simpa only [eq_of_same_circle nd hp hq he] using hx
  · intro hx
    exact ⟨p, hp, Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr hv, hx⟩⟩

theorem vertexColor_of_circle (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) {p : List Vertex × Bool}
    (hp : p ∈ l) {v : Vertex} (hv : v ∈ p.1) : vertexColor l v = p.2 :=
  vertexColor_of_circle_of_projection rows ((mem_labelings_iff _ _).mp hl).1 hp hv

/-- Encoding a labeled resolution assigns the same label to all vertices on a circle. -/
theorem vertexColor_constant (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) {x y : Vertex}
    (path : Connected (closedEdges rows) x y) : vertexColor l x = vertexColor l y := by
  induction path with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | edge he =>
    have hv := (closedEdges_endpoints he).1
    obtain ⟨c, hc, hx, hy⟩ := (closedComponents_connected rows hv).mpr (.edge he)
    have hProjection := ((mem_labelings_iff _ _).mp hl).1
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hProjection ▸ hc)
    exact (vertexColor_of_circle rows hl hp hx).trans (vertexColor_of_circle rows hl hp hy).symm

theorem vertexColor_mark (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) : vertexColor l mark = true := by
  have ⟨hProjection, hMarked⟩ := (mem_labelings_iff _ _).mp hl
  obtain ⟨c, hc, hm, _⟩ := marked_vertex_unique_block rows
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hProjection ▸ hc)
  exact (vertexColor_of_circle rows hl hp hm).trans (hMarked p hp hm)

theorem vertexColor_outside (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) {v : Vertex}
    (hv : v ∉ closedVertices n rows.length) : vertexColor l v = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨p, hp, both⟩ := List.any_eq_true.mp h
  have hm := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp both).1
  have hProjection := ((mem_labelings_iff _ _).mp hl).1
  have hc : p.1 ∈ closedComponents rows := hProjection ▸ List.mem_map_of_mem hp
  exact hv ((closedComponents_flatten_perm rows).mem_iff.mp (List.mem_flatten.mpr ⟨p.1, hc, hm⟩))

/-- Read a component label from its first vertex. -/
def readColor (cs : Components) (color : Vertex → Bool) : Labeling :=
  cs.map fun c => (c, color (c.headD mark))

private theorem headD_mem_of_ne_nil {c : List Vertex} (h : c ≠ []) : c.headD mark ∈ c := by
  cases c <;> simp_all

theorem readColor_mem (rows : ResolvedRows n) {color : Vertex → Bool}
    (constant : ∀ {x y}, Connected (closedEdges rows) x y → color x = color y)
    (marked : color mark = true) : readColor (closedComponents rows) color ∈
      labelings (closedComponents rows) := by
  refine (mem_labelings_iff _ _).mpr ⟨by simp [readColor, List.map_map, Function.comp_def], ?_⟩
  intro p hp hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  have head := headD_mem_of_ne_nil (closedComponents_nonempty hc)
  have hcGrid : c.headD mark ∈ closedVertices n rows.length :=
    (closedComponents_flatten_perm rows).mem_iff.mp (List.mem_flatten.mpr ⟨c, hc, head⟩)
  have path := (closedComponents_connected rows hcGrid).mp ⟨c, hc, head, hm⟩
  exact (constant path).trans marked

theorem readColor_vertexColor_of_projection (rows : ResolvedRows n) {l : Labeling}
    (hp : l.map Prod.fst = closedComponents rows) :
    readColor (closedComponents rows) (vertexColor l) = l := by
  unfold readColor
  rw [← hp, List.map_map]
  calc
    _ = l.map id := by
      apply List.map_congr_left
      intro p h
      have hc : p.1 ∈ closedComponents rows := hp ▸ List.mem_map_of_mem h
      have head := headD_mem_of_ne_nil (closedComponents_nonempty hc)
      exact Prod.ext rfl (vertexColor_of_circle_of_projection rows hp h head)
    _ = l := List.map_id l

theorem readColor_vertexColor (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) :
    readColor (closedComponents rows) (vertexColor l) = l :=
  readColor_vertexColor_of_projection rows ((mem_labelings_iff _ _).mp hl).1

theorem vertexColor_readColor (rows : ResolvedRows n) {color : Vertex → Bool}
    (constant : ∀ {x y}, Connected (closedEdges rows) x y → color x = color y)
    (marked : color mark = true)
    (outside : ∀ v ∉ closedVertices n rows.length, color v = false) :
    vertexColor (readColor (closedComponents rows) color) = color := by
  funext v
  have hl := readColor_mem rows constant marked
  by_cases hv : v ∈ closedVertices n rows.length
  · obtain ⟨c, hc, hm, _⟩ := closedComponents_unique_block rows hv
    have head := headD_mem_of_ne_nil (closedComponents_nonempty hc)
    have path := (closedComponents_connected rows hv).mp ⟨c, hc, hm, head⟩
    have hp : (c, color (c.headD mark)) ∈ readColor (closedComponents rows) color :=
      List.mem_map_of_mem hc
    exact (vertexColor_of_circle rows hl hp hm).trans (constant path).symm
  · exact (vertexColor_outside rows hl hv).trans (outside v hv).symm

private theorem labelDegree_add_marks (l : Labeling)
    (marked : ∀ p ∈ l, mark ∈ p.1 → p.2 = true) :
    labelDegree l = (l.map fun p => labelWeight p.2).sum +
      (l.countP fun p => p.1.contains mark : Nat) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have tail := ih (fun q hq => marked q (List.mem_cons_of_mem _ hq))
    have head := marked p List.mem_cons_self
    by_cases hm : mark ∈ p.1
    · have hX := head hm
      simp [labelDegree, hm, hX, labelWeight] at tail ⊢
      omega
    · simp [labelDegree, hm] at tail ⊢
      omega

private theorem sum_labelWeight (l : Labeling) :
    (l.map fun p => labelWeight p.2).sum = (l.length : Int) - 2 * l.countP Prod.snd := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    cases h : p.2 <;> simp [h, labelWeight] <;> omega

/-- In the bit-mask convention the reduced label degree is the number of
circles plus one, minus twice the number of X labels. -/
theorem labelDegree_eq_of_resolution (rows : ResolvedRows n) {l : Labeling}
    (hl : l ∈ labelings (closedComponents rows)) :
    labelDegree l = (componentCount rows : Int) + 1 - 2 * l.countP Prod.snd := by
  obtain ⟨projection, marked⟩ := (mem_labelings_iff _ _).mp hl
  have hlen : l.length = componentCount rows := by
    rw [← closedComponents_length, ← projection, List.length_map]
  have hmark : l.countP (fun p => p.1.contains mark) = 1 := by
    have h := markedCount_closedComponents rows
    simpa [← projection, Function.comp_def] using h
  rw [labelDegree_add_marks l marked, sum_labelWeight, hlen, hmark]
  omega

structure Generator (n : Nat) where
  rows : ResolvedRows n
  height : Nat
  labels : Labeling

def Generator.bidegree {n : Nat} (word : BraidWord n) (g : Generator n) : Int × Int :=
  (homologicalDegree word g.height, quantumShift word g.height + labelDegree g.labels)

private def stateGenerators (state : ResolvedRows n × Nat) : List (Generator n) :=
  (labelings (closedComponents state.1)).map (Generator.mk state.1 state.2)

/-- The finite list of enhanced resolutions, with the marked circle fixed to X. -/
def generators (b : Braid) : List (Generator b.gaps) :=
  (cubeStates b.word).flatMap stateGenerators

theorem mem_generators_iff (b : Braid) (g : Generator b.gaps) :
    g ∈ generators b ↔ (g.rows, g.height) ∈ cubeStates b.word ∧
      g.labels ∈ labelings (closedComponents g.rows) := by
  constructor
  · intro h
    obtain ⟨⟨rows, h⟩, hs, hl⟩ := List.mem_flatMap.mp h
    change g ∈ (labelings (closedComponents rows)).map (Generator.mk rows h) at hl
    obtain ⟨l, member, rfl⟩ := (List.mem_map (f := Generator.mk rows h)).mp hl
    exact ⟨hs, member⟩
  · rintro ⟨hs, hl⟩
    exact List.mem_flatMap.mpr ⟨(g.rows, g.height), hs, List.mem_map.mpr ⟨g.labels, hl, rfl⟩⟩

private theorem cubeStates_nodup (word : BraidWord n) : (cubeStates word).Nodup := by
  induction word with
  | nil => simp [cubeStates]
  | cons c word ih =>
    rw [cubeStates, List.Nodup, List.pairwise_flatMap]
    constructor
    · rintro ⟨rows, height⟩ _
      cases c.sign <;> simp
    · refine ih.imp ?_
      rintro ⟨left, i⟩ ⟨right, j⟩ different x hx y hy eq
      cases c with
      | mk index sign =>
        cases sign <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy <;>
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp_all

private theorem stateGenerators_nodup (s : ResolvedRows n × Nat) :
    (stateGenerators s).Nodup := by
  apply List.pairwise_map.mpr
  exact (labelings_nodup _).imp (by simp)

theorem generators_nodup (b : Braid) : (generators b).Nodup := by
  rw [generators, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun s _ => stateGenerators_nodup s, (cubeStates_nodup _).imp ?_⟩
  intro l r separate x hx y hy he
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
  exact separate (Prod.ext (congrArg Generator.rows he) (congrArg Generator.height he))

def gradedBasis (b : Braid) : BigradedBasis :=
  (generators b).map (Generator.bidegree b.word)

private theorem rankEulerCoefficient_append (left right : BigradedBasis) (q : Int) :
    rankEulerCoefficient (left ++ right) q =
      rankEulerCoefficient left q + rankEulerCoefficient right q := by
  simp only [rankEulerCoefficient, parityRank, List.countP_append, Int.natCast_add]
  omega

private theorem shifted_degree_count (rows : ResolvedRows n) (shift q : Int) :
    ((labelings (closedComponents rows)).countP (fun l => shift + labelDegree l == q) : Int) =
      labelCoefficient (componentCount rows - 1) (q - shift) := by
  rw [← resolution_degree_count rows (q - shift)]
  congr 1
  apply List.countP_congr
  intro l _
  simp only [beq_iff_eq]
  omega

private theorem state_euler (word : BraidWord n) (s : ResolvedRows n × Nat) (q : Int) :
    rankEulerCoefficient ((stateGenerators s).map (Generator.bidegree word)) q =
      paritySign (homologicalDegree word s.2) *
        labelCoefficient (componentCount s.1 - 1) (q - quantumShift word s.2) := by
  have hc := shifted_degree_count s.1 (quantumShift word s.2) q
  by_cases even : homologicalDegree word s.2 % 2 = 0
  · simpa [rankEulerCoefficient, parityRank, paritySign, stateGenerators, Generator.bidegree,
      Function.comp_def, even] using hc
  · have odd : homologicalDegree word s.2 % 2 = 1 := by omega
    simp [rankEulerCoefficient, parityRank, paritySign, stateGenerators, Generator.bidegree,
      Function.comp_def, odd, hc]

/-- Counting the concrete enhanced resolutions with homological signs gives
the reduced chain Euler coefficient in every quantum degree. -/
theorem gradedBasis_euler (b : Braid) (q : Int) :
    rankEulerCoefficient (gradedBasis b) q = reducedChainEulerCoefficient b q := by
  unfold gradedBasis generators reducedChainEulerCoefficient
  generalize cubeStates b.word = states
  induction states with
  | nil => rfl
  | cons s rest ih =>
    rw [List.flatMap_cons, List.map_append, rankEulerCoefficient_append, state_euler, ih]
    rfl

theorem jonesCoefficient_of_gradedBasis (b : Braid) (q : Int) :
    jonesCoefficient b (-2 * q) = paritySign q * rankEulerCoefficient (gradedBasis b) q := by
  rw [gradedBasis_euler, jonesCoefficient_at_quantumDegree]

theorem jones_unit_iff_gradedBasis_euler_unit (b : Braid) :
    jonesCoefficient b = oneCoefficient ↔ rankEulerCoefficient (gradedBasis b) = oneCoefficient :=
  (jonesCoefficient_eq_one_iff b).trans (by
    rw [show rankEulerCoefficient (gradedBasis b) = reducedChainEulerCoefficient b from
      funext (gradedBasis_euler b)])

end Jones.Khovanov.ChainBasis
