import ArborescentTopology.Wiring

/-!
# Transporting oriented strands across a marked sum
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

/-- Left and right pairs of boundary arrows in order of increasing second
coordinate. True means directed into this ball. -/
abbrev Flow := (Bool × Bool) × (Bool × Bool)

namespace Flow

def rev (p : Bool × Bool) := (!p.1, !p.2)
def opposite (f : Flow) : Flow := (rev f.1, rev f.2)
def mate (f : Flow) : Flow := (rev f.2, rev f.1)
def pullTurn (f : Flow) : Flow := ((f.1.2, f.2.2), (f.1.1, f.2.1))

def pull (a b : Bool) (f : Flow) : Flow :=
  let v := if a then f.swap else f
  if b then (v.1.swap, v.2.swap) else v

def translate (k : V) := pull (k.q % 2 == 1) (k.p % 2 == 1)

/-- The seam arrows, viewed from the left ball. If the left ball is
vertical the right one must run across, and determines these arrows. -/
def seam (p q : Wiring) (f : Flow) :=
  match p with
  | .h => rev f.1
  | .x => rev f.1.swap
  | _ => if q == Wiring.x then f.2.swap else f.2

def left (p q : Wiring) (f : Flow) : Flow := (f.1, seam p q f)
def right (p q : Wiring) (f : Flow) : Flow := (rev (seam p q f), f.2)

def crossingSign (inv : Bool) (f : Flow) : ℤ :=
  if inv == (f.1.1 == f.1.2) then 1 else -1

theorem reverse_sign (i : Bool) (f : Flow) : crossingSign i (opposite f) = crossingSign i f := by
  rcases f with ⟨⟨a, b⟩, _⟩
  cases a <;> cases b <;> rfl

theorem reverse_turn (f : Flow) : pullTurn (opposite f) = opposite (pullTurn f) := rfl

theorem reverse_translate (k : V) (f : Flow) :
    translate k (opposite f) = opposite (translate k f) := by
  unfold translate
  cases (k.q % 2 == 1) <;> cases (k.p % 2 == 1) <;> rfl

theorem reverse_cut (p q : Wiring) (f : Flow) :
    left p q (opposite f) = opposite (left p q f) ∧
    right p q (opposite f) = opposite (right p q f) := by
  cases p <;> cases q <;> exact ⟨rfl, rfl⟩

end Flow

namespace Wiring

open Flow

def fits (p : Wiring) (f : Flow) : Prop :=
  match p with
  | h => f.2 = Flow.rev f.1
  | v => f.1.1 ≠ f.1.2 ∧ f.2.1 ≠ f.2.2
  | x => f.2 = Flow.rev f.1.swap
  | ring => False

instance (p : Wiring) (f : Flow) : Decidable (fits p f) := by
  cases p <;> unfold fits <;> infer_instance

/-- Grade correction for the four boundary arrows. -/
def residual (p : Wiring) (f : Flow) : ℤ :=
  match p with
  | h | ring => 0
  | v => 2
  | x => if f.1.1 == f.1.2 then 2 else 0

theorem turn_fit (p : Wiring) : ∀ f : Flow, p.rotate.fits f →
    p.fits (pullTurn f) ∧ (p.residual (pullTurn f) + 2 - p.rotate.residual f) % 4 = 0 := by
  cases p <;> decide

theorem translate_fit (p : Wiring) (a b : Bool) : ∀ f : Flow, p.fits f →
    p.fits (pull a b f) ∧ p.residual (pull a b f) = p.residual f := by
  cases p <;> cases a <;> cases b <;> decide

theorem sum_fit (p q : Wiring) : ∀ f : Flow, (p.join q).fits f →
    p.fits (left p q f) ∧ q.fits (right p q f) ∧
    (p.residual (left p q f) + q.residual (right p q f) - (p.join q).residual f) % 4 = 0 := by
  cases p <;> cases q <;> decide

theorem close_fit (p q : Wiring) (h : p.single q) : ∀ f : Flow, p.fits f → q.fits (mate f) →
    p.residual f + q.residual (mate f) = 2 := by
  unfold single at h
  cases p <;> cases q <;> first | decide | simp at h

def arrows (p q : Wiring) : Flow :=
  if p == h || q == h then
    if p == v || q == v then ((true, false), (false, true)) else ((true, true), (false, false))
  else ((true, false), (true, false))

theorem oriented (p q : Wiring) (h : p.single q) :
    p.fits (arrows p q) ∧ q.fits (mate (arrows p q)) := by
  unfold single at h
  cases p <;> cases q <;> first | decide | simp at h

theorem unique (p q : Wiring) (h : p.single q) : ∀ f : Flow, p.fits f → q.fits (mate f) →
    f = arrows p q ∨ f = opposite (arrows p q) := by
  unfold single at h
  cases p <;> cases q <;> first | decide | simp at h

end Wiring

end Jones.Arborescent.Pillow.Geometry.Diagram
