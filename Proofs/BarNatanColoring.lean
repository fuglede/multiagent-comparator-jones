import Proofs.KhovanovConcreteCube

/-!
# Idempotent colorings of the braid resolution cube

A coloring fixes a subcube of resolutions. A coordinate can vary exactly
when both smoothings preserve the colors. For a knot, the marked coloring
with no varying coordinate is the alternating column coloring.
-/

namespace Jones.Khovanov.BarNatanColoring

open ConcreteCube ChainBasis ComponentGraph ResolutionComponents SmoothingOrientation
open CutPermutation (Coloring)

abbrev Color := Vertex → Bool

private def agrees (color : Color) (edges : List Edge) : Prop :=
  ∀ e ∈ edges, color e.1 = color e.2

private theorem agrees_iff_coloring (color : Color) (edges : List Edge) :
    agrees color edges ↔ Coloring edges color := by
  constructor
  · intro h x y path
    induction path with
    | refl => rfl
    | edge he => exact h _ he
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right
  · exact fun h edge mem => h (.edge mem)

def route (sign : Sign) (bit : Bool) : Routing :=
  if (match sign with | .positive => bit | .negative => !bit) then .capCup else .vertical

def accepts (word : BraidWord n) (color : Color) (i : Fin word.length) (bit : Bool) : Bool :=
  (rowEdges i.val word[i.val].index (route word[i.val].sign bit)).all
    (fun e => color e.1 == color e.2)

private theorem accepts_iff (word : BraidWord n) (color : Color) (i : Fin word.length) (bit : Bool) :
    accepts word color i bit = true ↔
      agrees color (rowEdges i.val word[i.val].index (route word[i.val].sign bit)) := by
  simp [accepts, agrees, List.all_eq_true]

def free (word : BraidWord n) (color : Color) (i : Fin word.length) : Bool :=
  accepts word color i false && accepts word color i true

def closedColors (w : BraidWord n) (color : Color) : Prop :=
  ∀ c ≤ n, color (w.length, c) = color (0, c)

private theorem rows_lookup (word : BraidWord n) (bits : Fin word.length → Bool)
    (i : Fin word.length) :
    (rows word bits)[i.val]? = some (word[i.val].index, route word[i.val].sign (bits i)) := by
  rw [rows, List.getElem?_map, rowAt_spec]
  rfl

private theorem rows_len (word : BraidWord n) (bits : Fin word.length → Bool) :
    (rows word bits).length = word.length := by simp [rows]

/-- At fixed colors, the row choices are independent. -/
theorem coloring_iff_rows (word : BraidWord n) (bits : Fin word.length → Bool) (color : Color) :
    Coloring (closedEdges (rows word bits)) color ↔
      closedColors word color ∧ ∀ i, accepts word color i (bits i) = true := by
  rw [← agrees_iff_coloring]
  constructor
  · intro h
    constructor
    · intro c hc
      apply h ((word.length, c), (0, c))
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨c, List.mem_range.mpr (by omega), by rw [rows_len]⟩
    · intro i
      apply (accepts_iff _ _ _ _).mpr
      intro e he
      apply h e
      apply List.mem_append_left
      exact List.mem_flatMap.mpr ⟨(_, i.val),
        List.mk_mem_zipIdx_iff_getElem?.mpr (rows_lookup word bits i), he⟩
  · rintro ⟨closure, each⟩ e he
    rcases List.mem_append.mp he with inRow | inClose
    · obtain ⟨⟨row, r⟩, hRow, h⟩ := List.mem_flatMap.mp inRow
      have hl := List.snd_lt_of_mem_zipIdx hRow
      rw [rows_len] at hl
      let i : Fin word.length := ⟨r, hl⟩
      have eq := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hRow).symm.trans
        (rows_lookup word bits i))
      rw [eq] at h
      exact (accepts_iff word color i (bits i)).mp (each i) e h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp inClose
      rw [rows_len]
      exact closure c (by have := List.mem_range.mp hc; omega)

private theorem rowEdges_agree_vertical (color : Color) (r : Nat) (i : Fin n) :
    agrees color (rowEdges r i .vertical) ↔
      color (r, i.val) = color (r+1, i.val) ∧
      color (r, i.val+1) = color (r+1, i.val+1) ∧
      ∀ j ≤ n, j ≠ i.val → j ≠ i.val + 1 → color (r,j) = color (r+1,j) := by
  simp [agrees, rowEdges, List.mem_map, and_assoc, Nat.lt_succ_iff]
  grind

private theorem rowEdges_agree_capCup (color : Color) (r : Nat) (i : Fin n) :
    agrees color (rowEdges r i .capCup) ↔
      color (r, i.val) = color (r, i.val+1) ∧
      color (r+1, i.val) = color (r+1, i.val+1) ∧
      ∀ j ≤ n, j ≠ i.val → j ≠ i.val + 1 → color (r,j) = color (r+1,j) := by
  simp [agrees, rowEdges, List.mem_map, and_assoc, Nat.lt_succ_iff]
  grind

private theorem agrees_modes (word : BraidWord n) (i : Fin word.length) (color : Color) :
    free word color i = true ↔
      agrees color (rowEdges i.val word[i.val].index .vertical) ∧
      agrees color (rowEdges i.val word[i.val].index .capCup) := by
  unfold free
  simp only [Bool.and_eq_true, accepts_iff]
  cases word[i.val].sign <;> simp [route, and_comm]

theorem free_iff_all_equal (word : BraidWord n) (i : Fin word.length) (color : Color)
    {bit : Bool} (one : accepts word color i bit = true) :
    free word color i = true ↔ color (i.val, word[i.val].index.val) =
      color (i.val+1, word[i.val].index.val+1) := by
  rw [agrees_modes, rowEdges_agree_vertical, rowEdges_agree_capCup]
  have h := (accepts_iff word color i bit).mp one
  cases hs : word[i.val].sign <;> cases bit <;>
    simp only [route, hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
      rowEdges_agree_capCup, rowEdges_agree_vertical] at h <;> grind

/-- At a forced crossing, following either original strand flips its color. -/
theorem forced_crossing (word : BraidWord n) (i : Fin word.length) (color : Color)
    {bit : Bool} (ok : accepts word color i bit = true) (forced : free word color i = false) :
    (color (i.val+1, word[i.val].index.val+1) = !color (i.val, word[i.val].index.val)) ∧
    (color (i.val+1, word[i.val].index.val) = !color (i.val, word[i.val].index.val+1)) ∧
    ∀ j ≤ n, j ≠ word[i.val].index.val → j ≠ word[i.val].index.val + 1 →
      color (i.val,j) = color (i.val+1,j) := by
  have ne : color (i.val, word[i.val].index.val) ≠ color (i.val+1, word[i.val].index.val+1) :=
    fun e => by rw [(free_iff_all_equal word i color ok).mpr e] at forced; cases forced
  have flip {a b : Bool} (different : a ≠ b) : b = !a := by
    cases a <;> cases b <;> simp_all
  have h := (accepts_iff word color i bit).mp ok
  refine ⟨flip ne, flip ?_, ?_⟩
  all_goals
    cases hs : word[i.val].sign <;> cases bit <;>
      simp only [route, hs, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false,
        rowEdges_agree_capCup, rowEdges_agree_vertical] at h
  all_goals first | exact h.2.2 | grind

theorem forced_bit_unique (word : BraidWord n) (color : Color) (i : Fin word.length)
    {a b : Bool} (ha : accepts word color i a = true) (hb : accepts word color i b = true)
    (forced : free word color i = false) : a = b := by
  cases a <;> cases b <;> simp_all [free]

private def oddColumn (j : Nat) : Bool := decide (j % 2 = 1)

private theorem oddColumn_succ (j : Nat) : oddColumn (j + 1) = !(oddColumn j) := by
  apply Bool.eq_iff_iff.mpr
  simp [oddColumn]
  omega

private def untwisted (color : Color) : Color :=
  fun v => color v ^^ oddColumn v.2

private def crossedRows (word : BraidWord n) : ResolvedRows n :=
  word.map fun c => (c.index, .crossed)

private theorem untwisted_coloring (word : BraidWord n) (bits : Fin word.length → Bool)
    (color : Color) (colored : Coloring (closedEdges (rows word bits)) color)
    (forced : ∀ i, free word color i = false) :
    Coloring (closedEdges (crossedRows word)) (untwisted color) := by
  have ⟨closure, each⟩ := (coloring_iff_rows word bits color).mp colored
  apply (agrees_iff_coloring _ _).mp
  intro e he
  rcases List.mem_append.mp he with inRow | inClose
  · obtain ⟨⟨row, r⟩, hRow, inEdges⟩ := List.mem_flatMap.mp inRow
    have hl := List.snd_lt_of_mem_zipIdx hRow
    simp only [crossedRows, List.length_map] at hl
    let i : Fin word.length := ⟨r, hl⟩
    have eq := List.mk_mem_zipIdx_iff_getElem?.mp hRow
    have indexed : (crossedRows word)[r]? = some (word[i.val].index, Routing.crossed) := by
      unfold crossedRows
      rw [List.getElem?_map, List.getElem?_eq_some_iff.mpr ⟨hl, rfl⟩]
      rfl
    have equal := Option.some.inj (eq.symm.trans indexed)
    rw [equal] at inEdges
    have ⟨a, b, others⟩ := forced_crossing word i color (each i) (forced i)
    simp only [rowEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inEdges
    rcases inEdges with (rfl | rfl) | other
    · change (color (i.val, word[i.val].index.val) ^^ oddColumn word[i.val].index.val) =
        (color (i.val + 1, word[i.val].index.val + 1) ^^ oddColumn (word[i.val].index.val + 1))
      rw [a, oddColumn_succ, Bool.not_xor_not]
    · change (color (i.val, word[i.val].index.val + 1) ^^ oddColumn (word[i.val].index.val+1)) =
        (color (i.val + 1, word[i.val].index.val) ^^ oddColumn word[i.val].index.val)
      rw [b, oddColumn_succ, Bool.not_xor, Bool.xor_not]
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp other
      have ⟨bound, differs⟩ := List.mem_filter.mp hj
      have ⟨ne, ne'⟩ : j ≠ word[i.val].index.val ∧ j ≠ word[i.val].index.val + 1 := by
        simpa using differs
      have same := others j (by have := List.mem_range.mp bound; omega) ne ne'
      exact congrArg (fun x => x ^^ oddColumn j) same
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp inClose
    simpa only [crossedRows, List.length_map, untwisted] using
      congrArg (fun x => x ^^ oddColumn c) (closure c (by have := List.mem_range.mp hc; omega))

private theorem knot_crossed_connected (b : Braid) (knot : IsKnot b)
    {x y : Vertex} (hx : x ∈ closedVertices b.gaps b.word.length)
    (hy : y ∈ closedVertices b.gaps b.word.length) :
    Connected (closedEdges (crossedRows b.word)) x y := by
  let rs := crossedRows b.word
  have len : rs.length = b.word.length := List.length_map _
  have hx' : x ∈ closedVertices b.gaps rs.length := by simpa only [len]
  have hy' : y ∈ closedVertices b.gaps rs.length := by simpa only [len]
  have single : (closedComponents rs).length = 1 :=
    (closedComponents_length rs).trans knot
  obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp single
  obtain ⟨cx, hcx, hmX, _⟩ := closedComponents_unique_block rs hx'
  obtain ⟨cy, hcy, hmY, _⟩ := closedComponents_unique_block rs hy'
  have eqX : cx = c := List.mem_singleton.mp (hc ▸ hcx)
  have eqY : cy = c := List.mem_singleton.mp (hc ▸ hcy)
  exact (closedComponents_connected rs hx').mp ⟨c, hc.symm ▸ List.mem_cons_self, eqX ▸ hmX, eqY ▸ hmY⟩

/-- If both resolutions preserve colors at every crossing of a knot,
the coloring is constant on its closure vertices. -/
theorem color_eq_of_all_free (b : Braid) (knot : IsKnot b) (s : State b.word)
    (allFree : ∀ i, free b.word s.color i = true) {x y : Vertex}
    (hx : x ∈ closedVertices b.gaps b.word.length)
    (hy : y ∈ closedVertices b.gaps b.word.length) : s.color x = s.color y := by
  have closure := ((coloring_iff_rows b.word s.bits s.color).mp s.colored).1
  apply (agrees_iff_coloring _ _).mp _ (knot_crossed_connected b knot hx hy)
  intro e he
  rcases List.mem_append.mp he with inRow | inClose
  · obtain ⟨⟨row,r⟩, hRow, inEdges⟩ := List.mem_flatMap.mp inRow
    have hr : r < b.word.length := by simpa [crossedRows] using List.snd_lt_of_mem_zipIdx hRow
    let i : Fin b.word.length := ⟨r, hr⟩
    have indexed : (crossedRows b.word)[r]? = some (b.word[i.val].index, Routing.crossed) := by
      simp [crossedRows, List.getElem?_eq_getElem hr, i]
    have equal := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hRow).symm.trans indexed)
    rw [equal] at inEdges
    obtain ⟨vert, cup⟩ := (agrees_modes b.word i s.color).mp (allFree i)
    have ⟨left, right, through⟩ := (rowEdges_agree_vertical s.color i.val b.word[i.val].index).mp vert
    have top := ((rowEdges_agree_capCup s.color i.val b.word[i.val].index).mp cup).1
    simp only [rowEdges, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at inEdges
    rcases inEdges with (rfl | rfl) | other
    · exact top.trans right
    · exact top.symm.trans left
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp other
      obtain ⟨range, differs⟩ := List.mem_filter.mp hj
      have ⟨ne, ne'⟩ : j ≠ b.word[i.val].index.val ∧ j ≠ b.word[i.val].index.val + 1 := by
        simpa using differs
      exact through j (by have := List.mem_range.mp range; omega) ne ne'
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp inClose
    simpa [crossedRows] using closure c (by have := List.mem_range.mp hc; omega)

/-- The canonical reduced idempotent coloring is X on even columns and
the other idempotent on odd columns. It is padded with false off-grid. -/
def canonicalColor (word : BraidWord n) : Color := fun v =>
  if v ∈ closedVertices n word.length then !(oddColumn v.2) else false

def canonicalBits (word : BraidWord n) (i : Fin word.length) : Bool :=
  match word[i.val].sign with
  | .positive => false
  | .negative => true

private theorem canonical_closed (word : BraidWord n) : closedColors word (canonicalColor word) := by
  intro c hc
  have htop : (0,c) ∈ closedVertices n word.length := mem_closedVertices.mpr ⟨Nat.zero_le _, hc⟩
  have hbottom : (word.length,c) ∈ closedVertices n word.length :=
    mem_closedVertices.mpr ⟨Nat.le_refl _, hc⟩
  simp [canonicalColor, htop, hbottom]

private theorem canonical_marked (word : BraidWord n) : canonicalColor word mark = true := by
  have hp : mark ∈ closedVertices n word.length := by simp [mark, mem_closedVertices]
  rw [canonicalColor, ite_eq_left hp]
  rfl

private theorem canonical_padded (word : BraidWord n) :
    ∀ x ∉ closedVertices n (rows word (canonicalBits word)).length, canonicalColor word x = false := by
  intro x hx
  rw [rows_len] at hx
  simp [canonicalColor, hx]

private theorem canonical_accepts (word : BraidWord n) (i : Fin word.length) :
    accepts word (canonicalColor word) i (canonicalBits word i) = true := by
  apply (accepts_iff _ _ _ _).mpr
  have hr : route word[i.val].sign (canonicalBits word i) = .vertical := by
    cases h : word[i.val].sign <;> simp only [canonicalBits, route, h] <;> rfl
  rw [hr, rowEdges_agree_vertical]
  have eqColor (j : Nat) (hj : j ≤ n) : canonicalColor word (i.val, j) =
      canonicalColor word (i.val+1, j) := by
    have h₁ : (i.val,j) ∈ closedVertices n word.length :=
      mem_closedVertices.mpr ⟨Nat.le_of_lt i.isLt, hj⟩
    have h₂ : (i.val+1,j) ∈ closedVertices n word.length :=
      mem_closedVertices.mpr ⟨i.isLt, hj⟩
    simp [canonicalColor, h₁, h₂]
  exact ⟨eqColor _ (Nat.le_of_lt word[i.val].index.isLt),
    eqColor _ word[i.val].index.isLt, fun j hj _ _ => eqColor j hj⟩

private theorem canonical_colored (word : BraidWord n) :
    Coloring (closedEdges (rows word (canonicalBits word))) (canonicalColor word) :=
  (coloring_iff_rows _ _ _).mpr ⟨canonical_closed word, canonical_accepts word⟩

private theorem row_forced_canonical (word : BraidWord n) (i : Fin word.length) :
    free word (canonicalColor word) i = false := by
  apply Bool.eq_false_iff.mpr
  intro both
  have same := (free_iff_all_equal word i (canonicalColor word) (canonical_accepts word i)).mp both
  have htop : (i.val, word[i.val].index.val) ∈ closedVertices n word.length :=
    mem_closedVertices.mpr ⟨Nat.le_of_lt i.isLt, Nat.le_of_lt word[i.val].index.isLt⟩
  have hbottom : (i.val+1, word[i.val].index.val+1) ∈ closedVertices n word.length :=
    mem_closedVertices.mpr ⟨i.isLt, word[i.val].index.isLt⟩
  simp only [canonicalColor, htop, hbottom, ite_true, oddColumn_succ, Bool.not_not] at same
  cases oddColumn word[i.val].index.val <;> simp at same

/-- The reduced state using the oriented smoothing and the canonical coloring. -/
def canonical (word : BraidWord n) : State word :=
  ⟨canonicalBits word,
    readColor (closedComponents (rows word (canonicalBits word))) (canonicalColor word),
    readColor_mem _ (fun h => canonical_colored word h) (canonical_marked word)⟩

theorem canonical_color (word : BraidWord n) : (canonical word).color = canonicalColor word :=
  vertexColor_readColor _ (fun h => canonical_colored word h) (canonical_marked word) (canonical_padded word)

theorem canonical_forced (word : BraidWord n) (i : Fin word.length) :
    free word (canonical word).color i = false := by
  rw [canonical_color]
  exact row_forced_canonical word i

theorem canonical_homological_degree (word : BraidWord n) : (canonical word).bidegree.1 = 0 := by
  have bits : List.ofFn (canonicalBits word) = word.map (fun c => c.sign == .negative) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_ofFn, List.getElem_map]
    unfold canonicalBits
    have index : i < word.length := by simpa using hi
    cases word[i]'index |>.sign <;> rfl
  change homologicalDegree word (codeHeight (canonicalBits word)) = 0
  rw [codeHeight, bits, List.countP_map, List.countP_eq_length_filter]
  simp [homologicalDegree, negativeCrossings, Function.comp_def]

/-- A knot has a unique reduced idempotent coloring with no free crossing. -/
theorem eq_canonical_of_knot_of_forced (b : Braid) (knot : IsKnot b) (s : State b.word)
    (forced : ∀ i, free b.word s.color i = false) : s = canonical b.word := by
  have untwisted := untwisted_coloring b.word s.bits s.color s.colored forced
  have hColor : s.color = canonicalColor b.word := by
    funext x
    by_cases inGrid : x ∈ closedVertices b.gaps b.word.length
    · have hmark : mark ∈ closedVertices b.gaps b.word.length := by simp [mark, mem_closedVertices]
      have h := untwisted (knot_crossed_connected b knot inGrid hmark)
      change (s.color x ^^ oddColumn x.2) = (s.color mark ^^ oddColumn 0) at h
      rw [s.marked] at h
      simp only [canonicalColor, inGrid, ite_true]
      have flip {a b : Bool} (hd : (a ^^ b) = true) : a = !b := by
        cases a <;> cases b <;> simp_all
      exact flip h
    · rw [s.padding x inGrid]
      simp [canonicalColor, inGrid]
  apply State.ext_by_bits_color
  · funext i
    have accepted := (coloring_iff_rows b.word s.bits s.color).mp s.colored
    apply forced_bit_unique b.word s.color i (accepted.2 i) _ (forced i)
    rw [hColor]
    exact canonical_accepts b.word i
  · exact hColor.trans (canonical_color b.word).symm

end Jones.Khovanov.BarNatanColoring
