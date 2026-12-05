import Proofs.BarNatanGeometricSaddles
import Proofs.BarNatanColorBasis

/-!
# Colorings with fixed labels away from a saddle

Choosing two colors on the cut components determines the whole
coloring over a fixed background. If the components are joined their
colors must agree. These facts identify the finite intermediate labels
in a change-of-basis calculation at a saddle.
-/

namespace Jones.Khovanov.ResolutionLabelDegree.Bridge

open ComponentGraph CutPermutation BarNatanLocalAlgebra ResolutionComponents ChainBasis

variable (b : Bridge)

/-- Use the two supplied labels on the cut components meeting the saddle. -/
noncomputable def recolor (background : Vertex → Bool) (a c : Bool) : Vertex → Bool := by
  classical
  exact fun x => if Connected b.edges b.a x then a
    else if Connected b.edges b.b x then c else background x

theorem recolor_left {background : Vertex → Bool} {a c : Bool} {x : Vertex}
    (connected : Connected b.edges b.a x) : b.recolor background a c x = a := by
  simp [recolor, connected]

theorem recolor_right {background : Vertex → Bool} {a c : Bool} {x : Vertex}
    (connected : Connected b.edges b.b x) : b.recolor background a c x = c := by
  have no : ¬Connected b.edges b.a x := fun h => b.separate (h.trans connected.symm)
  simp [recolor, no, connected]

@[simp] theorem recolor_at_left (background : Vertex → Bool) (a c : Bool) :
    b.recolor background a c b.a = a := b.recolor_left (.refl _)

@[simp] theorem recolor_at_right (background : Vertex → Bool) (a c : Bool) :
    b.recolor background a c b.b = c := b.recolor_right (.refl _)

theorem recolor_outside {background : Vertex → Bool} {a c : Bool} {x : Vertex}
    (hx : ¬b.Affected x) : b.recolor background a c x = background x := by
  have ha : ¬Connected b.edges b.a x := fun h => hx (.inl h)
  have hc : ¬Connected b.edges b.b x := fun h => hx (.inr h)
  simp [recolor, ha, hc]

theorem recolor_cut {background : Vertex → Bool} (colored : Coloring b.edges background)
    (a c : Bool) : Coloring b.edges (b.recolor background a c) := by
  intro x y he
  have path (z : Vertex) : Connected b.edges z x ↔ Connected b.edges z y :=
    ⟨fun h => h.trans he, fun h => h.trans he.symm⟩
  by_cases left : Connected b.edges b.a x
  · rw [b.recolor_left left, b.recolor_left ((path b.a).mp left)]
  · by_cases right : Connected b.edges b.b x
    · rw [b.recolor_right right, b.recolor_right ((path b.b).mp right)]
    · have h' : ¬b.Affected y := fun h => h.elim (fun h => left ((path b.a).mpr h))
        (fun h => right ((path b.b).mpr h))
      rw [b.recolor_outside (fun h => h.elim left right), b.recolor_outside h', colored he]

theorem recolor_joined {background : Vertex → Bool} (colored : Coloring b.edges background)
    (a : Bool) : Coloring b.joined (b.recolor background a a) := by
  intro x y he
  induction he with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right
  | edge h =>
    rcases List.mem_append.mp h with h | h
    · exact b.recolor_cut colored a a (.edge h)
    · cases List.mem_singleton.mp h
      simp

theorem recolor_eq {background color : Vertex → Bool} (colored : Coloring b.edges color)
    (agrees : ∀ x, ¬b.Affected x → color x = background x) :
    b.recolor background (color b.a) (color b.b) = color := by
  funext x
  by_cases hx : b.Affected x
  · rcases hx with hx | hx
    · rw [b.recolor_left hx, colored hx]
    · rw [b.recolor_right hx, colored hx]
  · rw [b.recolor_outside hx, agrees x hx]

/-- A pointwise basis coefficient factors into the conditions at the
two saddle sources and the unaffected part of the resolution. -/
theorem change_iff {input output : Vertex → Bool}
    (hin : Coloring b.edges input) (hout : Coloring b.edges output) :
    (∀ x, changeBasis (input x) (output x) = true) ↔
      (∀ x, ¬b.Affected x → changeBasis (input x) (output x) = true) ∧
      changeBasis (input b.a) (output b.a) = true ∧
      changeBasis (input b.b) (output b.b) = true := by
  constructor
  · intro test
    exact ⟨fun x _ => test x, test b.a, test b.b⟩
  · rintro ⟨away, left, right⟩ x
    by_cases hx : b.Affected x
    · rcases hx with hx | hx
      · rwa [← hin hx, ← hout hx]
      · rwa [← hin hx, ← hout hx]
    · exact away x hx

private theorem mem_of_edge_path {x y : Vertex} (h : Connected b.edges x y) :
    x ∈ b.vertices ↔ y ∈ b.vertices := by
  induction h with
  | refl _ => rfl
  | edge he => exact ⟨fun _ => (b.valid _ he).2, fun _ => (b.valid _ he).1⟩
  | symm _ ih => exact ih.symm
  | trans _ _ left right => exact left.trans right

theorem affected_mem {x : Vertex} (h : b.Affected x) : x ∈ b.vertices :=
  h.elim (fun h => (b.mem_of_edge_path h).mp b.a_mem) (fun h => (b.mem_of_edge_path h).mp b.b_mem)

def sideEdges (joined : Bool) : List Edge := if joined then b.joined else b.edges

theorem lift_to_side (joined : Bool) {x y : Vertex} (h : Connected b.edges x y) :
    Connected (b.sideEdges joined) x y := by
  cases joined
  · exact h
  · exact b.lift h

/-- Choices on the two affected cut components, respecting the joined
side and the marked label. -/
def localCompatible (joined : Bool) (a c : Bool) : Prop :=
  (joined = true → a = c) ∧
  (Connected b.edges b.a mark → a = true) ∧
  (Connected b.edges b.b mark → c = true)

theorem recolor_mark_iff {bg : Vertex → Bool} (marked : bg mark = true) {a c : Bool} :
    b.recolor bg a c mark = true ↔
      (Connected b.edges b.a mark → a = true) ∧ (Connected b.edges b.b mark → c = true) := by
  constructor
  · intro hm
    exact ⟨fun h => (b.recolor_left h).symm.trans hm, fun h => (b.recolor_right h).symm.trans hm⟩
  · intro hm
    by_cases h : b.Affected mark
    · exact h.elim (fun h => (b.recolor_left h).trans (hm.1 h))
        (fun h => (b.recolor_right h).trans (hm.2 h))
    · exact (b.recolor_outside h).trans marked

section Enumeration

variable {n : Nat} (rows : ResolvedRows n) (joined : Bool)

private theorem side_coloring {bg : Vertex → Bool} (hbg : Coloring b.edges bg)
    {a c : Bool} (compatible : b.localCompatible joined a c) :
    Coloring (b.sideEdges joined) (b.recolor bg a c) := by
  cases joined
  · exact b.recolor_cut hbg a c
  · have eq := compatible.1 rfl
    subst c
    exact b.recolor_joined hbg a

theorem recolor_in_basis
    (paths : ∀ x y, Connected (closedEdges rows) x y ↔ Connected (b.sideEdges joined) x y)
    {bg : Vertex → Bool} (hbg : Coloring b.edges bg) (marked : bg mark = true)
    {a c : Bool} (compatible : b.localCompatible joined a c) :
    readColor (closedComponents rows) (b.recolor bg a c) ∈ labelings (closedComponents rows) :=
  readColor_mem rows (fun h => b.side_coloring joined hbg compatible ((paths _ _).mp h))
    ((b.recolor_mark_iff marked).mpr compatible.2)

theorem vertexColor_recolor
    (vertices : b.vertices = closedVertices n rows.length)
    (paths : ∀ x y, Connected (closedEdges rows) x y ↔ Connected (b.sideEdges joined) x y)
    {bg : Vertex → Bool} (hbg : Coloring b.edges bg) (marked : bg mark = true)
    (padding : ∀ x ∉ b.vertices, bg x = false) {a c : Bool}
    (compatible : b.localCompatible joined a c) :
    vertexColor (readColor (closedComponents rows) (b.recolor bg a c)) = b.recolor bg a c :=
  vertexColor_readColor rows (fun h => b.side_coloring joined hbg compatible ((paths _ _).mp h))
    ((b.recolor_mark_iff marked).mpr compatible.2) (fun x hx =>
      have no : x ∉ b.vertices := fun h => hx (vertices ▸ h)
      (b.recolor_outside (fun h => no (b.affected_mem h))).trans (padding x no))

def sourcePairs : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

@[simp] theorem mem_sourcePairs (p : Bool × Bool) : p ∈ sourcePairs := by
  rcases p with ⟨a,c⟩
  cases a <;> cases c <;> decide

/-- The filtered reduced basis with a fixed unaffected background is
enumerated by precisely the compatible local pairs. -/
theorem filter_labelings_perm
    (vertices : b.vertices = closedVertices n rows.length)
    (paths : ∀ x y, Connected (closedEdges rows) x y ↔ Connected (b.sideEdges joined) x y)
    {bg : Vertex → Bool} (hbg : Coloring b.edges bg) (marked : bg mark = true)
    (padding : ∀ x ∉ b.vertices, bg x = false) :
    letI := Classical.propDecidable
    ((labelings (closedComponents rows)).filter (fun l => decide
      (∀ x, ¬b.Affected x → vertexColor l x = bg x))).Perm
      ((sourcePairs.filter (fun p => decide (b.localCompatible joined p.1 p.2))).map
        (fun p => readColor (closedComponents rows) (b.recolor bg p.1 p.2))) := by
  classical
  let allowed (p : Bool × Bool) := decide (b.localCompatible joined p.1 p.2)
  let paint (p : Bool × Bool) := readColor (closedComponents rows) (b.recolor bg p.1 p.2)
  have recover (p : Bool × Bool) (hp : p ∈ sourcePairs.filter allowed) :
      vertexColor (paint p) = b.recolor bg p.1 p.2 :=
    b.vertexColor_recolor rows joined vertices paths hbg marked padding
      (of_decide_eq_true (List.mem_filter.mp hp).2)
  have ndPairs : sourcePairs.Nodup := by decide
  have nd : ((sourcePairs.filter allowed).map paint).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (ndPairs.filter _)
    intro p q hp hq ne eq
    have same := (recover p hp).symm.trans ((congrArg vertexColor eq).trans (recover q hq))
    exact ne (Prod.ext (by simpa using congrFun same b.a) (by simpa using congrFun same b.b))
  refine (List.perm_ext_iff_of_nodup ((labelings_nodup _).filter _) nd).mpr ?_
  intro l
  simp only [List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨valid, fixed⟩
    let color := vertexColor l
    have colored : Coloring (closedEdges rows) color := fun ⦃_ _⦄ h => vertexColor_constant rows valid h
    have cut : Coloring b.edges color := fun ⦃_ _⦄ h => colored ((paths _ _).mpr (b.lift_to_side joined h))
    have paintColor := b.recolor_eq cut fixed
    let p : Bool × Bool := (color b.a, color b.b)
    have compatible : b.localCompatible joined p.1 p.2 := by
      refine ⟨?_, ?_⟩
      · intro same
        apply colored
        apply (paths _ _).mpr
        simpa [sideEdges, same] using b.connected_join
      · exact (b.recolor_mark_iff marked).mp (by rw [paintColor]; exact vertexColor_mark rows valid)
    refine ⟨p, ⟨mem_sourcePairs p, decide_eq_true compatible⟩, ?_⟩
    change paint p = l
    dsimp only [paint, p]
    rw [paintColor, readColor_vertexColor rows valid]
  · rintro ⟨p, ⟨_, admissible⟩, rfl⟩
    have compatible : b.localCompatible joined p.1 p.2 := of_decide_eq_true admissible
    refine ⟨b.recolor_in_basis rows joined paths hbg marked compatible, ?_⟩
    rw [b.vertexColor_recolor rows joined vertices paths hbg marked padding compatible]
    exact fun _ hx => b.recolor_outside hx

/-- Restrict a coefficient sum to the local color choices when its
summands vanish off the prescribed background. -/
theorem sum_labelings_eq_sourcePairs
    (vertices : b.vertices = closedVertices n rows.length)
    (paths : ∀ x y, Connected (closedEdges rows) x y ↔ Connected (b.sideEdges joined) x y)
    {bg : Vertex → Bool} (hbg : Coloring b.edges bg) (marked : bg mark = true)
    (padding : ∀ x ∉ b.vertices, bg x = false) (f : Labeling → Bool)
    (support : ∀ l ∈ labelings (closedComponents rows),
      (∀ x, ¬b.Affected x → vertexColor l x = bg x) ∨ f l = false) :
    letI := Classical.propDecidable
    Linearization.sum (labelings (closedComponents rows)) f =
      Linearization.sum sourcePairs (fun p => decide (b.localCompatible joined p.1 p.2) &&
        f (readColor (closedComponents rows) (b.recolor bg p.1 p.2))) := by
  classical
  have perm := Linearization.sum_perm (b.filter_labelings_perm rows joined vertices paths hbg marked padding) f
  simp only [Linearization.sum_map, Linearization.sum_filter] at perm
  rw [← perm]
  apply Linearization.sum_congr
  intro l hl
  rcases support l hl with agrees | zero
  · rw [decide_eq_true agrees, Bool.true_and]
  · simp [zero]

end Enumeration

end Jones.Khovanov.ResolutionLabelDegree.Bridge
