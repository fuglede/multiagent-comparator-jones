import Proofs.CutPermutation

/-!
# Label transport through the cut quotient

The labeling on components incident to the cut is determined by the labels
at their tails. The other components are unchanged in every completed
graph and retain their labels independently.
-/

namespace Jones.CutPermutation

open ComponentGraph

def Coloring (edges : List Edge) (labels : Vertex → Bool) : Prop :=
  ∀ ⦃x y⦄, Connected edges x y → labels x = labels y

namespace CutGraph

variable (g : CutGraph)

def Affected (x : Vertex) : Prop :=
  ∃ a : g.Tail, Connected g.edges x a.val

theorem affected_tail (a : g.Tail) : g.Affected a.val :=
  ⟨a, .refl _⟩

theorem affected_congr {x y : Vertex} (h : Connected g.edges x y) :
    g.Affected x ↔ g.Affected y :=
  ⟨fun ⟨a,ha⟩ => ⟨a,h.symm.trans ha⟩,
    fun ⟨a,ha⟩ => ⟨a,h.trans ha⟩⟩

theorem affected_completed_congr (sigma : g.Tail → g.Tail) {x y : Vertex}
    (h : Connected (g.completedEdges sigma) x y) : g.Affected x ↔ g.Affected y := by
  constructor
  · intro hx
    by_cases hy : g.Affected y
    · exact hy
    · have hCut := g.unaffected sigma (fun a ha => hy ⟨a,ha⟩) h.symm
      exact (hy ((g.affected_congr hCut).2 hx)).elim
  · intro hy
    by_cases hx : g.Affected x
    · exact hx
    · have hCut := g.unaffected sigma (fun a ha => hx ⟨a,ha⟩) h
      exact (hx ((g.affected_congr hCut).2 hy)).elim

/-- Labels on components disjoint from the cut must be constant under
cut connectivity. Their values on affected components are irrelevant. -/
def Background (labels : Vertex → Bool) : Prop :=
  ∀ ⦃x y⦄, ¬ g.Affected x → Connected g.edges x y → labels x = labels y

def TailColoring (sigma : g.Tail → g.Tail) (labels : g.Tail → Bool) : Prop :=
  ∀ a b, Connected (g.quotientEdges sigma) a.val b.val → labels a = labels b

def restrict (labels : Vertex → Bool) : g.Tail → Bool :=
  fun a => labels a.val

theorem restrict_coloring (sigma : g.Tail → g.Tail) {labels : Vertex → Bool}
    (h : Coloring (g.completedEdges sigma) labels) :
    g.TailColoring sigma (g.restrict labels) :=
  fun a b hab => h ((g.connected_iff_quotient sigma a b).2 hab)

/-- Extend labels on cut tails to all vertices, keeping a prescribed
background on the components disjoint from the cut. -/
noncomputable def fill (tails : g.Tail → Bool) (background : Vertex → Bool)
    (x : Vertex) : Bool := by
  classical
  exact if h : g.Affected x then tails h.choose else background x

theorem fill_of_path (tails : g.Tail → Bool) (background : Vertex → Bool)
    {x : Vertex} (a : g.Tail) (h : Connected g.edges x a.val) :
    g.fill tails background x = tails a := by
  unfold fill
  have hx : g.Affected x := ⟨a,h⟩
  rw [dite_eq_left hx]
  exact congrArg tails (g.eq_of_connected_tails _ _ (hx.choose_spec.symm.trans h))

theorem fill_outside (tails : g.Tail → Bool) (background : Vertex → Bool)
    {x : Vertex} (hx : ¬g.Affected x) :
    g.fill tails background x = background x := by
  unfold fill
  rw [dite_eq_right hx]

theorem restrict_fill (tails : g.Tail → Bool) (background : Vertex → Bool) :
    g.restrict (g.fill tails background) = tails := by
  funext a
  exact g.fill_of_path tails background a (.refl _)

/-- Filling valid quotient labels and a valid background gives a
labeling of the full reconnection. -/
theorem fill_coloring (sigma : g.Tail → g.Tail) {tails : g.Tail → Bool}
    {background : Vertex → Bool} (ht : g.TailColoring sigma tails) (hb : g.Background background) :
    Coloring (g.completedEdges sigma) (g.fill tails background) := by
  intro x y he
  by_cases hx : g.Affected x
  · obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb'⟩ := (g.affected_completed_congr sigma he).1 ⟨a,ha⟩
    rw [g.fill_of_path tails background a ha, g.fill_of_path tails background b hb']
    apply ht a b
    apply (g.connected_iff_quotient sigma a b).1
    exact (g.lift_cut_path sigma ha).symm.trans (he.trans (g.lift_cut_path sigma hb'))
  · have hy : ¬g.Affected y := fun h => hx ((g.affected_completed_congr sigma he).2 h)
    rw [g.fill_outside tails background hx, g.fill_outside tails background hy]
    exact hb hx (g.unaffected sigma (fun a ha => hx ⟨a,ha⟩) he)

/-- A coloring with the prescribed values outside the cut is uniquely
determined by its labels on the cut tails. -/
theorem fill_eq_of_coloring (sigma : g.Tail → g.Tail) {labels background : Vertex → Bool}
    (h : Coloring (g.completedEdges sigma) labels)
    (outside : ∀ x, ¬g.Affected x → labels x = background x) :
    g.fill (g.restrict labels) background = labels := by
  funext x
  by_cases hx : g.Affected x
  · obtain ⟨a,ha⟩ := hx
    rw [g.fill_of_path (g.restrict labels) background a ha]
    exact (h (g.lift_cut_path sigma ha)).symm
  · rw [g.fill_outside (g.restrict labels) background hx]
    exact (outside x hx).symm

/-- A fixed mark on an affected component means X on the tail of its
original cut path, throughout the entire face. -/
theorem fill_mark_iff (tails : g.Tail → Bool) (background : Vertex → Bool)
    {mark : Vertex} (a : g.Tail) (h : Connected g.edges mark a.val) :
    g.fill tails background mark = true ↔ tails a = true := by
  rw [g.fill_of_path tails background a h]

end CutGraph

end Jones.CutPermutation
