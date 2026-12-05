import Proofs.ResolutionComponents
import Proofs.CutLabels

/-!
# Rigid colorings of the braid resolution cube

A color is constant on each smoothed circle. Fixing the colors at the
vertices leaves, independently at each crossing, zero, one, or two
allowed smoothings. For a coloring with exactly one allowed smoothing
at every crossing, flipping the colors in alternate columns gives
a coloring constant on the original braid strands.
-/

namespace Jones.Khovanov.DeformationColoring

open ComponentGraph ResolutionComponents CutPermutation

abbrev Color := Vertex → Bool

structure Corners where
  topLeft : Bool
  topRight : Bool
  bottomLeft : Bool
  bottomRight : Bool

namespace Corners

def vertical (q : Corners) : Prop :=
  q.topLeft = q.bottomLeft ∧ q.topRight = q.bottomRight

def capCup (q : Corners) : Prop :=
  q.topLeft = q.topRight ∧ q.bottomLeft = q.bottomRight

def diagonalDifferent (q : Corners) : Prop :=
  q.topLeft ≠ q.bottomRight ∧ q.topRight ≠ q.bottomLeft

def allowed (q : Corners) (cap : Bool) : Prop :=
  if cap then q.capCup else q.vertical

theorem rigid_iff_diagonalDifferent (q : Corners) :
    (∃ cap : Bool, q.allowed cap ∧ ¬q.allowed (!cap)) ↔ q.diagonalDifferent := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [allowed, vertical, capCup, diagonalDifferent]

theorem both_iff_monochrome (q : Corners) :
    q.allowed false ∧ q.allowed true ↔
      q.topLeft = q.topRight ∧ q.topLeft = q.bottomLeft ∧ q.topLeft = q.bottomRight := by
  obtain ⟨a,b,c,d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;> simp [allowed, vertical, capCup]

end Corners

def corners (l : Color) (row col : Nat) : Corners :=
  ⟨l (row,col), l (row,col + 1), l (row + 1,col), l (row + 1,col + 1)⟩

def rowOutside (l : Color) (row : Nat) (i : Fin n) : Prop :=
  ∀ c, c ≤ n → c ≠ i.val → c ≠ i.val + 1 → l (row,c) = l (row + 1,c)

def rowInside (l : Color) (row : Nat) (i : Fin n) : Routing → Prop
  | .vertical => (corners l row i.val).vertical
  | .capCup => (corners l row i.val).capCup
  | .crossed =>
    (corners l row i.val).topLeft = (corners l row i.val).bottomRight ∧
      (corners l row i.val).topRight = (corners l row i.val).bottomLeft

theorem row_coloring (l : Color) (r : Nat) (i : Fin n) (routing : Routing) :
    (∀ e ∈ rowEdges r i routing, l e.1 = l e.2) ↔ rowOutside l r i ∧ rowInside l r i routing := by
  cases routing <;>
    simp [rowEdges, rowOutside, rowInside, corners, Corners.vertical, Corners.capCup,
      List.mem_filter, List.mem_range, Nat.lt_succ_iff]
  all_goals
    constructor
    · rintro ⟨first,second,rest⟩
      exact ⟨fun c hc hne hne' => rest r c (r + 1) c c hc hne hne' rfl rfl rfl rfl, first, second⟩
    · rintro ⟨rest,first,second⟩
      refine ⟨first,second,?_⟩
      intro r₁ c₁ r₂ c₂ c hc hne hne' hr₁ hc₁ hr₂ hc₂
      subst r₁ c₁ r₂ c₂
      exact rest c hc hne hne'

private theorem coloring_edges {edges : List Edge} {l : Color} :
    Coloring edges l ↔ ∀ e ∈ edges, l e.1 = l e.2 := by
  constructor
  · intro h e he
    exact h (.edge he)
  · intro h x y p
    induction p with
    | refl _ => rfl
    | edge he => exact h _ he
    | symm _ ih => exact ih.symm
    | trans _ _ left right => exact left.trans right

private theorem member_numbered_row {row : Fin m → Fin n × Routing}
    {x : (Fin n × Routing) × Nat} :
    x ∈ (List.ofFn row).zipIdx ↔ ∃ r : Fin m, x = (row r, r.val) := by
  obtain ⟨data,k⟩ := x
  rw [List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · intro h
    obtain ⟨hk,e⟩ := List.getElem?_eq_some_iff.mp h
    let r : Fin m := ⟨k,by simpa using hk⟩
    refine ⟨r,Prod.ext ?_ rfl⟩
    exact e.symm.trans (List.getElem_ofFn hk)
  · rintro ⟨r,e⟩
    have hk : k = r.val := congrArg Prod.snd e
    subst k
    apply List.getElem?_eq_some_iff.mpr
    exact ⟨by simp, (List.getElem_ofFn _).trans (congrArg Prod.fst e).symm⟩

theorem closure_coloring (row : Fin m → Fin n × Routing) (l : Color) :
    Coloring (closedEdges (List.ofFn row)) l ↔
      (∀ c, c ≤ n → l (m,c) = l (0,c)) ∧
      ∀ r : Fin m, rowOutside l r.val (row r).1 ∧ rowInside l r.val (row r).1 (row r).2 := by
  rw [coloring_edges]
  constructor
  · intro h
    constructor
    · intro c hc
      apply h ((m,c),(0,c))
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨c,List.mem_range.mpr (Nat.lt_succ_of_le hc),by simp⟩
    · intro r
      apply (row_coloring ..).mp
      intro e he
      exact h e (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨(row r,r.val),member_numbered_row.mpr ⟨r,rfl⟩,he⟩))
  · rintro ⟨closure,h⟩ e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_,hm,he'⟩ := List.mem_flatMap.mp he
      obtain ⟨r,rfl⟩ := member_numbered_row.mp hm
      exact (row_coloring ..).mpr (h r) e he'
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
      simpa only [List.length_ofFn] using closure c (Nat.le_of_lt_succ (List.mem_range.mp hc))

abbrev Choices (w : BraidWord n) := Fin w.length → Bool

def crossingIndex (w : BraidWord n) (r : Fin w.length) : Fin n := w[r.val].index

def smoothingRows (w : BraidWord n) (cap : Choices w) : List (Fin n × Routing) :=
  List.ofFn fun r => (crossingIndex w r, if cap r then .capCup else .vertical)

def crossedRows (w : BraidWord n) : List (Fin n × Routing) :=
  w.map fun c => (c.index, .crossed)

def FixedArcs (w : BraidWord n) (l : Color) : Prop :=
  (∀ c, c ≤ n → l (w.length,c) = l (0,c)) ∧
    ∀ r : Fin w.length, rowOutside l r.val (crossingIndex w r)

def Admissible (w : BraidWord n) (cap : Choices w) (l : Color) : Prop :=
  Coloring (closedEdges (smoothingRows w cap)) l

def Rigid (w : BraidWord n) (cap : Choices w) (l : Color) : Prop :=
  Admissible w cap l ∧
    ∀ r, ¬ (corners l r.val (crossingIndex w r).val).allowed (!(cap r))

theorem admissible_iff (w : BraidWord n) (cap : Choices w) (l : Color) :
    Admissible w cap l ↔
      FixedArcs w l ∧ ∀ r, (corners l r.val (crossingIndex w r).val).allowed (cap r) := by
  rw [Admissible, smoothingRows, closure_coloring]
  have localEq (r : Fin w.length) :
      rowInside l r.val (crossingIndex w r) (if cap r then .capCup else .vertical) ↔
      (corners l r.val (crossingIndex w r).val).allowed (cap r) := by
    cases cap r <;> simp [rowInside, Corners.allowed]
  simp only [FixedArcs, localEq, forall_and, and_assoc]

/-- At fixed colors the admissible states form a product of the
independently allowed choices at the crossings. -/
theorem admissible_change (w : BraidWord n) (cap : Choices w) (l : Color)
    (colored : Admissible w cap l) (r : Fin w.length) (bit : Bool) :
    Admissible w (fun s => if s = r then bit else cap s) l ↔
      (corners l r.val (crossingIndex w r).val).allowed bit := by
  obtain ⟨fixed, legal⟩ := (admissible_iff w cap l).mp colored
  rw [admissible_iff, and_iff_right fixed]
  constructor
  · intro h
    simpa using h r
  · intro h s
    by_cases e : s = r
    · subst s
      simpa using h
    · simpa [e] using legal s

def columnParity (c : Nat) : Bool := c % 2 == 1

theorem columnParity_succ (c : Nat) : columnParity (c + 1) = !(columnParity c) := by
  apply Bool.eq_iff_iff.mpr
  simpa [columnParity, beq_iff_eq] using (show (c + 1) % 2 = 1 ↔ c % 2 ≠ 1 by omega)

def recolor (l : Color) : Color := fun v => l v ^^ columnParity v.2

private theorem xor_same_iff (a b p : Bool) : ((a ^^ p) = (b ^^ p)) ↔ a = b := by
  cases a <;> cases b <;> cases p <;> decide

private theorem xor_flip_iff (a b p : Bool) : ((a ^^ p) = (b ^^ !p)) ↔ a ≠ b := by
  cases a <;> cases b <;> cases p <;> decide

private theorem xor_flip_iff' (a b p : Bool) : ((a ^^ !p) = (b ^^ p)) ↔ a ≠ b := by
  cases a <;> cases b <;> cases p <;> decide

theorem crossed_coloring_iff (w : BraidWord n) (l : Color) :
    Coloring (closedEdges (crossedRows w)) (recolor l) ↔
      FixedArcs w l ∧ ∀ r, (corners l r.val (crossingIndex w r).val).diagonalDifferent := by
  have asList : crossedRows w = List.ofFn (fun r : Fin w.length => (crossingIndex w r, .crossed)) := by
    calc
      _ = (List.ofFn (fun r : Fin w.length => w[r.val])).map (fun c => (c.index, .crossed)) := by
        rw [List.ofFn_getElem]
        rfl
      _ = _ := by rw [List.map_ofFn]; rfl
  rw [asList, closure_coloring]
  have outside (r : Fin w.length) :
      rowOutside (recolor l) r.val (crossingIndex w r) ↔ rowOutside l r.val (crossingIndex w r) := by
    simp only [rowOutside, recolor, xor_same_iff]
  have inside (r : Fin w.length) :
      rowInside (recolor l) r.val (crossingIndex w r) .crossed ↔
        (corners l r.val (crossingIndex w r).val).diagonalDifferent := by
    simp only [rowInside, corners, recolor, Corners.diagonalDifferent, columnParity_succ,
      xor_flip_iff, xor_flip_iff']
  simp only [FixedArcs, outside, inside, recolor, xor_same_iff, forall_and, and_assoc]

/-- The rigid colorings are exactly the colorings of the original closed
braid, after the alternate-column color change. -/
theorem rigid_exists_iff (w : BraidWord n) (l : Color) :
    (∃ cap : Choices w, Rigid w cap l) ↔
      Coloring (closedEdges (crossedRows w)) (recolor l) := by
  classical
  rw [crossed_coloring_iff]
  constructor
  · rintro ⟨cap, h, alt⟩
    obtain ⟨fixed, legal⟩ := (admissible_iff ..).mp h
    exact ⟨fixed,fun r => (Corners.rigid_iff_diagonalDifferent _).mp ⟨cap r, legal r, alt r⟩⟩
  · rintro ⟨fixed, opp⟩
    have localChoice (r : Fin w.length) := (Corners.rigid_iff_diagonalDifferent _).mpr (opp r)
    let cap : Choices w := fun r => (localChoice r).choose
    exact ⟨cap, (admissible_iff ..).mpr ⟨fixed,fun r => (localChoice r).choose_spec.1⟩,
      fun r => (localChoice r).choose_spec.2⟩

theorem rigid_choices_unique (w : BraidWord n) (l : Color) {cap cap' : Choices w}
    (rigid : Rigid w cap l) (other : Admissible w cap' l) : cap = cap' := by
  funext r
  have h := (admissible_iff ..).mp other |>.2 r
  by_cases same : cap r = cap' r
  · exact same
  · have alt : cap' r = !(cap r) := by
      cases ha : cap r <;> cases hb : cap' r <;> simp_all
    rw [alt] at h
    exact (rigid.2 r h).elim


def prescribedColor (w : BraidWord n) (v : Vertex) : Bool :=
  if v ∈ closedVertices n w.length then !(columnParity v.2) else false

private theorem prescribed_at (w : BraidWord n) (r c : Nat) (hr : r ≤ w.length) (hc : c ≤ n) :
    prescribedColor w (r,c) = !(columnParity c) := by
  have inside : (r,c) ∈ closedVertices n w.length := mem_closedVertices.mpr ⟨hr,hc⟩
  exact ite_eq_left inside

private theorem prescribed_fixed (w : BraidWord n) : FixedArcs w (prescribedColor w) := by
  constructor
  · intro c hc
    rw [prescribed_at w _ _ (by omega) hc, prescribed_at w _ _ (by omega) hc]
  · intro r c hc _ _
    rw [prescribed_at w _ _ (by omega) hc, prescribed_at w _ _ r.isLt hc]

/-- At the prescribed coloring, only the all-vertical resolution is
admissible, even if the braid closes to a link. -/
theorem prescribed_rigid (w : BraidWord n) : Rigid w (fun _ => false) (prescribedColor w) := by
  have vertical (r : Fin w.length) : (corners (prescribedColor w) r.val (crossingIndex w r).val).vertical := by
    let j := crossingIndex w r
    change prescribedColor w (r.val,j.val) = prescribedColor w (r.val + 1,j.val) ∧
      prescribedColor w (r.val,j.val + 1) = prescribedColor w (r.val + 1,j.val + 1)
    have h₀ : r.val ≤ w.length := Nat.le_of_lt r.isLt
    have h₁ : r.val + 1 ≤ w.length := r.isLt
    have hL : j.val ≤ n := Nat.le_of_lt j.isLt
    have hR : j.val + 1 ≤ n := j.isLt
    rw [prescribed_at w _ _ h₀ hL, prescribed_at w _ _ h₁ hL,
      prescribed_at w _ _ h₀ hR, prescribed_at w _ _ h₁ hR]
    exact ⟨rfl,rfl⟩
  have noCup (r : Fin w.length) : ¬ (corners (prescribedColor w) r.val (crossingIndex w r).val).capCup := by
    let j := crossingIndex w r
    intro cap
    have neq : prescribedColor w (r.val,j.val) ≠ prescribedColor w (r.val,j.val + 1) := by
      rw [prescribed_at w _ _ (Nat.le_of_lt r.isLt) (Nat.le_of_lt j.isLt),
        prescribed_at w _ _ (Nat.le_of_lt r.isLt) j.isLt, columnParity_succ]
      cases columnParity j.val <;> decide
    exact neq cap.1
  exact ⟨(admissible_iff ..).mpr ⟨prescribed_fixed w, vertical⟩, noCup⟩

private theorem crossed_connected_of_isKnot (b : Braid) (knot : IsKnot b)
    {v : Vertex} (hv : v ∈ closedVertices b.gaps b.word.length) :
    Connected (closedEdges (crossedRows b.word)) v (0,0) := by
  let rows := crossedRows b.word
  have rowsLength : rows.length = b.word.length := List.length_map _
  have hx : v ∈ closedVertices b.gaps rows.length := by simpa only [rowsLength] using hv
  have length : (closedComponents rows).length = 1 :=
    (closedComponents_length rows).trans knot
  obtain ⟨block,hBlock⟩ := List.length_eq_one_iff.mp length
  have flat := closedComponents_flatten_perm rows
  rw [hBlock, List.flatten_cons, List.flatten_nil, List.append_nil] at flat
  have h0 : (0,0) ∈ closedVertices b.gaps rows.length := by simp [mem_closedVertices]
  exact (closedComponents_connected rows hx).mp
    ⟨block,by simp [hBlock],flat.mem_iff.mpr hx,flat.mem_iff.mpr h0⟩

/-- A marked, padded rigid coloring of a knot closure is unique. Its
smoothing is vertical at every crossing. -/
theorem rigid_marked_knot (b : Braid) (knot : IsKnot b) (cap : Choices b.word) (l : Color)
    (marked : l (0,0) = true)
    (padded : ∀ v, v ∉ closedVertices b.gaps b.word.length → l v = false) :
    Rigid b.word cap l ↔ cap = (fun _ => false) ∧ l = prescribedColor b.word := by
  constructor
  · intro rigid
    have crossed := (rigid_exists_iff b.word l).mp ⟨cap,rigid⟩
    have eqL : l = prescribedColor b.word := by
      funext v
      by_cases hv : v ∈ closedVertices b.gaps b.word.length
      · have color := crossed (crossed_connected_of_isKnot b knot hv)
        have h0 : recolor l (0,0) = true := by simp [recolor, columnParity, marked]
        have h : l v ^^ columnParity v.2 = true := color.trans h0
        rw [prescribedColor, ite_eq_left hv]
        cases hp : columnParity v.2 <;> simpa [hp] using h
      · rw [prescribedColor, ite_eq_right hv]
        exact padded v hv
    refine ⟨?_,eqL⟩
    subst l
    exact rigid_choices_unique b.word (prescribedColor b.word) rigid (prescribed_rigid b.word).1
  · rintro ⟨rfl,rfl⟩
    exact prescribed_rigid b.word

/-- The prescribed rigid state has X at the mark and false outside the grid. -/
theorem prescribed_marked (w : BraidWord n) : prescribedColor w (0,0) = true := by
  rw [prescribed_at w 0 0 (Nat.zero_le _) (Nat.zero_le _)]
  rfl

theorem prescribed_padded (w : BraidWord n) (v : Vertex)
    (hv : v ∉ closedVertices n w.length) : prescribedColor w v = false :=
  ite_eq_right hv

end Jones.Khovanov.DeformationColoring
