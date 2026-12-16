import ArborescentTopology.Simultaneous

/-!
# Attaching maps of a marked picture

Flatten the already charged tree in traversal order. Every leaf and
edge retains its slot or marking, with one entry per incidence being
drawn. The same list controls both the simultaneous homeomorphism
and the sum of word costs.
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Jones.Arborescent.Tree Connector Assembly Gluing

def cost : List Box → ℤ
  | [] => 0
  | d :: ds => d.replacement.word.cost + cost ds

theorem cost_append (u v : List Box) : cost (u ++ v) = cost u + cost v := by
  induction u with
  | nil => simp [cost]
  | cons d u ih => simp [cost, ih, add_assoc]

/-- At a rational leaf the required datum is the image of the meridian.
At a middle edge the whole marked affine map is specified. -/
def Leaf (a : Slot) (d : Box) : Prop :=
  d.target.linearPart.act ⟨1, 0⟩ = a.x.shift a.n

def Linked {a : Slot} : {o : Option Slot} → Link a o → Box → Prop
  | _, .endBox _, d => Leaf a d
  | _, .middle e, d => d.target = e.marking

def Planned : {x : Branch} → {o : Option Slot} → Plan x o → List Box → Prop
  | _, _, .leaf, l => l = []
  | _, _, .node _ p g q h, l => ∃ u v d e, Planned p u ∧ Linked g d ∧
      Planned q v ∧ Linked h e ∧ l = u ++ [d] ++ v ++ [e]

def Attached : {x : Presentation} → Picture x → List Box → Prop
  | _, .empty, l => l = []
  | _, .single f _ _ _, l => ∃ d e k, Leaf f.a d ∧ Leaf f.b e ∧ Leaf f.c k ∧ l = [d, e, k]
  | _, .split p g q, l => ∃ u v d, Planned p u ∧ d.target = g.marking ∧
      Planned q v ∧ l = u ++ [d] ++ v
  | _, .sum p q, l => ∃ u v, Attached p u ∧ Attached q v ∧ l = u ++ v

private theorem from_leaf {a : Slot} {c : ℤ} (h : LeafWords a c) :
    ∃ d : Box, Leaf a d ∧ (d.replacement.word.cost : ℤ) = c := by
  obtain ⟨w, e, rfl⟩ := h
  let g : M.Marking := ⟨w.val, ⟨0, 0⟩⟩
  obtain ⟨r, hr⟩ := M.correct_marks g Path.S Path.T w rfl
  exact ⟨⟨g, ⟨w, r⟩, hr⟩, e, rfl⟩

private theorem from_link {a : Slot} {o : Option Slot} {c : ℤ} {g : Link a o}
    (h : g.Words Path.S Path.T c) :
    ∃ d : Box, Linked g d ∧ (d.replacement.word.cost : ℤ) = c := by
  cases g with
  | endBox => exact from_leaf h
  | middle e =>
    obtain ⟨w, r, rfl⟩ := h
    exact ⟨⟨e.marking, w, r⟩, rfl, rfl⟩

private theorem from_plan {x : Branch} {o : Option Slot} {p : Plan x o} {c : ℤ}
    (h : p.Words Path.S Path.T c) : ∃ l, Planned p l ∧ cost l = c := by
  induction p generalizing c with
  | leaf => exact ⟨[], rfl, Eq.symm h⟩
  | node _ p g q h' i j =>
    obtain ⟨_, _, _, _, s, t, u, v, rfl⟩ := h
    obtain ⟨a, ha, ea⟩ := i s
    obtain ⟨b, hb, eb⟩ := j u
    obtain ⟨d, hd, ed⟩ := from_link t
    obtain ⟨e, he, ee⟩ := from_link v
    exact ⟨_, ⟨a, b, d, e, ha, hd, hb, he, rfl⟩, by
      simp only [cost_append, cost, ea, eb, ed, ee, add_zero]⟩

theorem from_picture {x : Presentation} {p : Picture x} {c : ℤ}
    (h : p.Words Path.S Path.T c) : ∃ l, Attached p l ∧ cost l = c := by
  induction p generalizing c with
  | empty => exact ⟨[], rfl, Eq.symm h⟩
  | single f _ _ _ =>
    obtain ⟨_, _, _, a, b, k, rfl⟩ := h
    obtain ⟨d, hd, ed⟩ := from_leaf a
    obtain ⟨e, he, ee⟩ := from_leaf b
    obtain ⟨z, hz, ez⟩ := from_leaf k
    exact ⟨_, ⟨d, e, z, hd, he, hz, rfl⟩, by simp only [cost, ed, ee, ez, add_zero, add_assoc]⟩
  | split p g q =>
    obtain ⟨_, _, _, a, ⟨w, r, rfl⟩, b, rfl⟩ := h
    obtain ⟨u, hu, eu⟩ := from_plan a
    obtain ⟨v, hv, ev⟩ := from_plan b
    exact ⟨_, ⟨u, v, ⟨g.marking, w, r⟩, hu, rfl, hv, rfl⟩, by
      simp only [cost_append, cost, eu, ev, add_zero]⟩
  | sum p q i j =>
    obtain ⟨_, _, a, b, rfl⟩ := h
    obtain ⟨u, hu, eu⟩ := i a
    obtain ⟨v, hv, ev⟩ := j b
    exact ⟨_, ⟨u, v, hu, hv, rfl⟩, by rw [cost_append, eu, ev]⟩

/-- All attachment points are tracked through the homeomorphism, down
to the parametrization of the four connecting strands in each collar. -/
def Preserved (l : List Box) : Prop :=
  ∀ {L R : Type} [TopologicalSpace L] [TopologicalSpace R]
    (a : Fin l.length × Boundary → L) (b : Fin l.length × Boundary → R),
    ∃ e : Joined a b (Box.before l.get) ≃ₜ Joined a b (Box.after l.get),
      (∀ x, e (left a b (Box.before l.get) x) = left a b (Box.after l.get) x) ∧
      (∀ y, e (right a b (Box.before l.get) y) = right a b (Box.after l.get) y) ∧
      ∀ j c t, e (middle a b (Box.before l.get) (t, j, mark c)) =
        middle a b (Box.after l.get) (t, j, mark c)

theorem preserved (l : List Box) : Preserved l := by
  intro L R _ _ a b
  exact Box.simultaneous l.get a b

theorem drawing_bound {x : Presentation} (p : Picture x) :
    ∃ l, Attached p l ∧ Preserved l ∧ cost l ≤ x.score.cost ∧
      2 * cost l ≤ 63 * x.score.level ∧ 24 * cost l ≤ 5 * x.score.curvature := by
  obtain ⟨ev, c, w, h⟩ := p.draw Path.S Path.T
  obtain ⟨l, a, rfl⟩ := from_picture w
  obtain ⟨_, i, j, _⟩ := paper _ ev
  exact ⟨l, a, preserved l, h, by omega, by omega⟩

end Jones.Arborescent.Pillow.Geometry
