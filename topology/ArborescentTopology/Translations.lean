import ArborescentTopology.Presented

/-!
# Changing integral offsets preserves the writhe and the polynomial of a knot diagram
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

def unmark : Diagram → Diagram
  | .horizontal => .horizontal
  | .vertical => .vertical
  | .tile i => .tile i
  | .turn d => .turn d.unmark
  | .translate _ d => d.unmark
  | .sum d e => .sum d.unmark e.unmark

theorem raw_unmark (d : Diagram) : d.unmark.raw = d.raw := by
  induction d <;> simp_all [raw, unmark]

theorem wires_unmark (d : Diagram) : d.unmark.wires = d.wires := by
  induction d <;> simp_all [wires, unmark]

theorem count_unmark (d : Diagram) : d.unmark.count = d.count := by
  rw [← cost, raw_unmark, cost]

/-- Every translate of a balanced boundary orientation either fixes or
reverses all four arrows. No global reversal of the knot is required. -/
theorem pull_dichotomy (p : Wiring) (a b : Bool) : ∀ f : Flow, p.fits f →
    Flow.pull a b f = f ∨ Flow.pull a b f = f.opposite := by
  cases p <;> cases a <;> cases b <;> decide

theorem signed_unmark (d : Diagram) (f : Flow) (h : d.wires.fits f) :
    d.unmark.signedCount f = d.signedCount f := by
  induction d generalizing f with
  | horizontal | vertical | tile => rfl
  | turn d i =>
    exact i _ (d.wires.turn_fit _ h).1
  | translate k d i =>
    rw [unmark, i f h, signedCount]
    rcases pull_dichotomy d.wires (k.q%2 == 1) (k.p%2 == 1) f h with a | a
    · rw [Flow.translate, a]
    · rw [Flow.translate, a, signed_reverse]
  | sum d e i j =>
    obtain ⟨l,r,_⟩ := d.wires.sum_fit e.wires f h
    rw [unmark, signedCount, wires_unmark, wires_unmark, i _ l, j _ r, signedCount]

theorem single_unmark (d e : Diagram) :
    SingleCycle d.unmark e.unmark ↔ SingleCycle d e := by
  rw [SingleCycle, wires_unmark, wires_unmark, SingleCycle]

theorem writhe_unmark (d e : Diagram) (h : SingleCycle d e) :
    writhe d.unmark e.unmark = writhe d e := by
  obtain ⟨a,b⟩ := Wiring.oriented _ _ h
  dsimp only [writhe]
  rw [wires_unmark, wires_unmark, signed_unmark _ _ a, signed_unmark _ _ b]

theorem polynomial_unmark (d e : Diagram) (h : SingleCycle d e) :
    polynomial d.unmark e.unmark = polynomial d e := by
  rw [polynomial, raw_unmark, raw_unmark, writhe_unmark d e h, polynomial]

theorem mutations {d e a b : Diagram} (l : d.unmark = a.unmark) (r : e.unmark = b.unmark)
    (h : IsConnected (d.close e)) :
    IsCircle (a.close b) ∧ writhe d e = writhe a b ∧ polynomial d e = polynomial a b := by
  have x := single_of_connected _ _ h
  have y := (single_unmark _ _).mpr x
  rw [l,r] at y
  have z := (single_unmark _ _).mp y
  refine ⟨single_circle _ _ z, ?_, ?_⟩
  · rw [← writhe_unmark _ _ x, ← writhe_unmark _ _ z, l, r]
  · rw [← polynomial_unmark _ _ x, ← polynomial_unmark _ _ z, l, r]

end Jones.Arborescent.Pillow.Geometry.Diagram
