import Proofs.BracketWireProjection

/-! Presentation changes of a port diagram, including crossing order,
edge directions and quarter turns of the reference crossing ports. -/

namespace Jones.PortBracket

open ComponentGraph DirectedCutComponents

def undirected (edges : List Edge) (e : Edge) : Prop := e ∈ edges ∨ (e.2,e.1) ∈ edges

theorem undirected_append (a b : List Edge) (e : Edge) :
    undirected (a ++ b) e ↔ undirected a e ∨ undirected b e := by
  simp only [undirected, List.mem_append]
  constructor
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)
  · rintro ((h | h) | (h | h))
    · exact .inl (.inl h)
    · exact .inr (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inr h)

theorem circleCount_congr {vs ws : List Vertex} {a b : List Edge} (nodup : vs.Nodup)
    (vertices : vs.Perm ws) (edges : ∀ e, undirected a e ↔ undirected b e) :
    circleCount vs a = circleCount ws b := by
  have transfer {s t : List Vertex} {es fs : List Edge} (v : s.Perm t)
      (rel : ∀ e, undirected fs e → undirected es e) (h : validEdges s es = true) :
      validEdges t fs = true := by
    rw [validEdges_iff] at h ⊢
    intro e he
    rcases rel e (.inl he) with direct | reverse
    · exact ⟨v.mem_iff.mp (h e direct).1,v.mem_iff.mp (h e direct).2⟩
    · exact ⟨v.mem_iff.mp (h _ reverse).2,v.mem_iff.mp (h _ reverse).1⟩
  have same : validEdges vs a = validEdges ws b := Bool.eq_iff_iff.mpr
    ⟨transfer vertices (fun e => (edges e).mpr),transfer vertices.symm (fun e => (edges e).mp)⟩
  by_cases valid : validEdges vs a = true
  · have other := same ▸ valid
    simp only [circleCount, valid, other, ↓reduceIte]
    refine graphComponentCount_eq_of_projection _ _ _ _ nodup (vertices.nodup_iff.mp nodup)
      ((validEdges_iff ..).mp valid) ((validEdges_iff ..).mp other) id
      (fun _ => vertices.mem_iff.mp) (fun y hy => ⟨y,vertices.mem_iff.mpr hy,rfl⟩)
      (fun x _ y _ same => (show x = y from same) ▸ Connected.refl x) ?_ ?_
    · intro e he
      rcases (edges e).mp (.inl he) with direct | reverse
      · exact .edge direct
      · exact (Connected.edge reverse).symm
    · intro e he
      have ends := (validEdges_iff ..).mp other e he
      refine ⟨e.1,vertices.mem_iff.mpr ends.1,e.2,vertices.mem_iff.mpr ends.2,rfl,rfl,?_⟩
      rcases (edges e).mpr (.inl he) with direct | reverse
      · exact .edge direct
      · exact (Connected.edge reverse).symm
  · simp [circleCount, ← same, valid]

private theorem stateSum_append_comm (u v : List Crossing) (f : List Edge → Int → Int)
    (respect : ∀ {xs ys}, xs.Perm ys → ∀ e, f xs e = f ys e) :
    stateSum (u ++ v) f = stateSum (v ++ u) f := by
  rw [stateSum_append, stateSum_interchange, stateSum_append]
  congr 1
  funext b q
  congr 1
  funext a p
  rw [Int.add_comm p q]
  exact respect List.perm_append_comm _

theorem stateSum_perm {u v : List Crossing} (perm : u.Perm v) (f : List Edge → Int → Int)
    (respect : ∀ {xs ys}, xs.Perm ys → ∀ e, f xs e = f ys e) :
    stateSum u f = stateSum v f := by
  induction perm generalizing f with
  | nil => rfl
  | cons c _ ih =>
    simp only [stateSum]
    congr 1 <;> apply ih <;> intro a b p e <;> exact respect (p.append_left _) _
  | swap a b tail =>
    change stateSum (([b] ++ [a]) ++ tail) f = stateSum (([a] ++ [b]) ++ tail) f
    rw [stateSum_append ([b] ++ [a]) tail, stateSum_append ([a] ++ [b]) tail]
    apply stateSum_append_comm
    intro xs ys p e
    congr 1
    funext right q
    exact respect (p.append_right _) _
  | trans _ _ left right => exact (left f respect).trans (right f respect)

theorem Diagram.bracket_congr {a b : Diagram} (nodup : a.vertices.Nodup)
    (vertices : a.vertices.Perm b.vertices) (wires : ∀ e, undirected a.wires e ↔ undirected b.wires e)
    (crossings : a.crossings.Perm b.crossings) : a.bracket = b.bracket := by
  funext e
  unfold Diagram.bracket
  rw [stateSum_perm crossings _ (fun p power => by
    rw [circleCount_perm _ nodup (p.append_right _)])]
  congr 1
  funext edges power
  rw [circleCount_congr nodup vertices (fun edge =>
    (undirected_append ..).trans ((or_congr Iff.rfl (wires edge)).trans (undirected_append ..).symm))]

private def hasEdge (edges : List Edge) (e : Edge) : Bool :=
  edges.contains e || edges.contains (e.2,e.1)

private theorem undirected_of_edgewise {a b : List Edge}
    (forward : ∀ e ∈ a, hasEdge b e = true) (backward : ∀ e ∈ b, hasEdge a e = true) :
    ∀ e, undirected a e ↔ undirected b e := by
  have oneWay {s t : List Edge} (inc : ∀ e ∈ s, hasEdge t e = true) (e : Edge) :
      undirected s e → undirected t e := by
    cases e
    rintro (direct | reverse)
    · simpa only [hasEdge, undirected, Bool.or_eq_true, List.contains_iff_mem] using inc _ direct
    · simpa only [hasEdge, undirected, Bool.or_eq_true, List.contains_iff_mem, or_comm]
        using inc _ reverse
  intro e
  exact ⟨oneWay forward e,oneWay backward e⟩

def Diagram.checkSameGraph (a b : Diagram) : Bool :=
  decide (a.vertices.Perm b.vertices) && decide (a.crossings.Perm b.crossings) &&
    a.wires.all (hasEdge b.wires) && b.wires.all (hasEdge a.wires)

theorem Diagram.checkSameGraph_sound {a b : Diagram} (nodup : a.vertices.Nodup)
    (h : a.checkSameGraph b = true) : a.bracket = b.bracket := by
  simp only [Diagram.checkSameGraph, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact Diagram.bracket_congr nodup h.1.1.1 (undirected_of_edgewise h.1.2 h.2) h.1.1.2

/-- Reindex the reference ports by a quarter turn. The two smoothings
exchange their roles, so the reference sign also changes. -/
def Crossing.quarterTurn (c : Crossing) : Crossing :=
  ⟨c.topRight,c.bottomRight,c.topLeft,c.bottomLeft,c.sign.flip⟩

private theorem quarterTurn_pairs (c : Crossing) (e : Edge) :
    (undirected c.quarterTurn.through e ↔ undirected c.capCup e) ∧
      (undirected c.quarterTurn.capCup e ↔ undirected c.through e) := by
  obtain ⟨u,v⟩ := e
  simp only [Crossing.quarterTurn, Crossing.through, Crossing.capCup, undirected,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor <;> constructor <;> intro h <;> grind

theorem Diagram.quarterTurn_bracket (d : Diagram) (c : Crossing) (nodup : d.vertices.Nodup) :
    ({d with crossings := c.quarterTurn :: d.crossings} : Diagram).bracket =
      ({d with crossings := c :: d.crossings} : Diagram).bracket := by
  funext e
  simp only [Diagram.bracket, stateSum]
  have first (edges : List Edge) :
      circleCount d.vertices ((c.quarterTurn.through ++ edges) ++ d.wires) =
        circleCount d.vertices ((c.capCup ++ edges) ++ d.wires) := by
    apply circleCount_congr nodup (List.Perm.refl _)
    intro edge
    simp only [undirected_append, (quarterTurn_pairs c edge).1]
  have second (edges : List Edge) :
      circleCount d.vertices ((c.quarterTurn.capCup ++ edges) ++ d.wires) =
        circleCount d.vertices ((c.through ++ edges) ++ d.wires) := by
    apply circleCount_congr nodup (List.Perm.refl _)
    intro edge
    simp only [undirected_append, (quarterTurn_pairs c edge).2]
  have sign : c.quarterTurn.sign.exponent = -c.sign.exponent := by
    cases h : c.sign <;> simp [Crossing.quarterTurn, h, Sign.flip, Sign.exponent]
  simp only [first, second, sign, Int.sub_eq_add_neg, Int.neg_neg]
  exact Int.add_comm _ _

def Crossing.inverseQuarterTurn (c : Crossing) : Crossing :=
  ⟨c.bottomLeft,c.topLeft,c.bottomRight,c.topRight,c.sign.flip⟩

private theorem inverseQuarterTurn_bracket (d : Diagram) (c : Crossing) (nodup : d.vertices.Nodup) :
    ({d with crossings := c.inverseQuarterTurn :: d.crossings} : Diagram).bracket =
      ({d with crossings := c :: d.crossings} : Diagram).bracket := by
  have h := d.quarterTurn_bracket c.inverseQuarterTurn nodup
  have turn : c.inverseQuarterTurn.quarterTurn = c := by cases c; cases ‹Sign› <;> rfl
  rw [turn] at h
  exact h.symm

/-- Use the opposite reference direction for the underpass, keeping the
overpass direction. This changes the reference ports and sign. -/
def Crossing.reverseUnder (c : Crossing) : Crossing :=
  match c.sign with
  | .positive => c.quarterTurn
  | .negative => c.inverseQuarterTurn

theorem Crossing.reverseUnder_ports (c : Crossing) : c.reverseUnder.ports ⊆ c.ports := by
  intro v hv
  cases h : c.sign <;>
    simp [Crossing.reverseUnder, Crossing.quarterTurn, Crossing.inverseQuarterTurn, Crossing.ports, h,
      or_left_comm, or_comm] at hv ⊢ <;> exact hv

theorem Diagram.reverseUnder_bracket (d : Diagram) (c : Crossing) (nodup : d.vertices.Nodup) :
    ({d with crossings := c.reverseUnder :: d.crossings} : Diagram).bracket =
      ({d with crossings := c :: d.crossings} : Diagram).bracket := by
  cases h : c.sign
  · simpa only [Crossing.reverseUnder, h] using d.quarterTurn_bracket c nodup
  · simpa only [Crossing.reverseUnder, h] using inverseQuarterTurn_bracket d c nodup

end Jones.PortBracket
