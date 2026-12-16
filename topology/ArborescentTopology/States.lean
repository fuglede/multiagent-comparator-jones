import ArborescentTopology.CloseParts

/-!
# Crossing choices and their actual smoothings in the three-sphere
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Diagram

open Raw Raw.Moves Raw.Laurent Resolution

/-- Each crossing has two resolutions, horizontal (false) and vertical (true). -/
def State : Diagram → Type
  | .horizontal | .vertical => Unit
  | .tile _ => Bool
  | .turn d | .translate _ d => d.State
  | .sum d e => d.State × e.State

instance states : (d : Diagram) → Fintype d.State
  | .horizontal | .vertical => inferInstanceAs (Fintype Unit)
  | .tile _ => inferInstanceAs (Fintype Bool)
  | .turn d | .translate _ d => states d
  | .sum d e =>
    letI := states d
    letI := states e
    inferInstanceAs (Fintype (d.State × e.State))

theorem state_card (d : Diagram) : Fintype.card d.State = 2 ^ d.count := by
  induction d with
  | horizontal | vertical => exact Fintype.card_unit
  | tile _ => exact Fintype.card_bool
  | turn _ i | translate _ _ i => exact i
  | sum d e i j =>
    change Fintype.card (d.State × e.State) = 2 ^ (d.count + e.count)
    rw [Fintype.card_prod, i, j, pow_add]

def resolve : (d : Diagram) → d.State → Diagram
  | .horizontal, _ => .horizontal
  | .vertical, _ => .vertical
  | .tile _, b => if (show Bool from b) then .vertical else .horizontal
  | .turn d, s => .turn (d.resolve s)
  | .translate k d, s => .translate k (d.resolve s)
  | .sum d e, s => .sum (d.resolve s.1) (e.resolve s.2)

theorem resolved_count (d : Diagram) (s : d.State) : (d.resolve s).count = 0 := by
  induction d with
  | horizontal | vertical => rfl
  | tile _ => cases (show Bool from s) <;> rfl
  | turn _ i | translate _ _ i => exact i s
  | sum d e i j => rw [resolve, count, i, j, Nat.zero_add]

def power : (d : Diagram) → d.State → ℤ
  | .horizontal, _ | .vertical, _ => 0
  | .tile inv, b => if inv == b then -1 else 1
  | .turn d, s | .translate _ d, s => d.power s
  | .sum d e, s => d.power s.1 + e.power s.2

def matching : (d : Diagram) → d.State → Bool
  | .horizontal, _ => false
  | .vertical, _ => true
  | .tile _, b => b
  | .turn d, s => !(d.matching s)
  | .translate _ d, s => d.matching s
  | .sum d e, s => d.matching s.1 || e.matching s.2

def internal : (d : Diagram) → d.State → ℕ
  | .horizontal, _ | .vertical, _ | .tile _, _ => 0
  | .turn d, s | .translate _ d, s => d.internal s
  | .sum d e, s =>
    d.internal s.1 + e.internal s.2 + Resolution.loop (d.matching s.1) (e.matching s.2)

theorem smooth (d : Diagram) (s : d.State) :
    Smooth (d.resolve s).realize (d.matching s) (d.internal s) := by
  induction d with
  | horizontal => exact .start false
  | vertical => exact .start true
  | tile _ =>
    cases (show Bool from s)
    · exact .start false
    · exact .start true
  | turn d i => exact (i s).turn _
  | translate k d i => exact (i s).flip _
  | sum d e i j => exact (i s.1).sum (j s.2)

def smoothing (d e : Diagram) (s : d.State) (t : e.State) :=
  (d.resolve s).close (e.resolve t)

theorem smoothing_components (d e : Diagram) (s : d.State) (t : e.State) :
    (parts (smoothing d e s t)).Finite ∧
    Resolution.count (smoothing d e s t) =
      d.internal s + e.internal t + closing (d.matching s) (e.matching t) :=
  (d.smooth s).components (e.smooth t)

end Jones.Arborescent.Pillow.Geometry.Diagram
