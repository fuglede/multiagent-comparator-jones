import ArborescentTopology.Concrete
import ArborescentTopology.Detection

/-!
# Marked diagrams assembled from concrete crossing balls and planar matchings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry

open Raw Raw.Moves Ball SumBall

inductive Diagram where
  | horizontal
  | vertical
  | tile (inv : Bool)
  | turn (d : Diagram)
  | translate (k : V) (d : Diagram)
  | sum (d e : Diagram)

namespace Diagram

def realize : Diagram → Set Ball
  | .horizontal => flat
  | .vertical => slope ⟨0, 1⟩
  | .tile b => crossing b
  | .turn d => action M.turn ⟨0, 1⟩ d.realize
  | .translate k d => action M.one k d.realize
  | .sum d e => join d.realize e.realize

def raw : Diagram → Expr
  | .horizontal => O
  | .vertical => Vt
  | .tile b => step b O
  | .turn d => d.raw.turn
  | .translate _ d => d.raw
  | .sum d e => d.raw.sum e.raw

def count : Diagram → ℕ
  | .horizontal | .vertical => 0
  | .tile _ => 1
  | .turn d | .translate _ d => d.count
  | .sum d e => d.count + e.count

theorem cost (d : Diagram) : d.raw.cost = d.count := by
  induction d with
  | horizontal | vertical => rfl
  | tile b => cases b <;> rfl
  | turn _ i | translate _ _ i => exact i
  | sum _ _ i j => exact congrArg₂ Nat.add i j

theorem placed (d : Diagram) : ∃ A, Placed join d.raw A ∧ Relative A d.realize := by
  induction d with
  | horizontal => exact ⟨_, rfl, .refl _⟩
  | vertical => exact ⟨_, (Three.vertical_placed _).mpr rfl, .refl _⟩
  | tile b =>
    refine ⟨_, ?_, single_crossing b⟩
    rw [raw, Placed.step_iff]
    exact ⟨⟨0, 0⟩, flat, rfl, by cases b <;> rfl⟩
  | turn d i =>
    obtain ⟨A, a, r⟩ := i
    exact ⟨_, ⟨⟨0, 1⟩, A, a, rfl⟩, action_relative r _ _ (by decide)⟩
  | translate k d i =>
    obtain ⟨A, a, r⟩ := i
    exact ⟨_, a.translate k, action_relative r _ _ (by decide)⟩
  | sum d e i j =>
    obtain ⟨A, a, r⟩ := i
    obtain ⟨B, b, t⟩ := j
    exact ⟨_, Three.putTogether a b, join_relative r t⟩

def close (d e : Diagram) := Three.round '' Three.numerator d.realize e.realize

theorem transport {d e : Diagram} (h : Three.AllClosures join d.raw e.raw) :
    Three.Unknotted (d.close e) := by
  obtain ⟨A, a, r⟩ := d.placed
  obtain ⟨B, b, t⟩ := e.placed
  exact ((Three.numerator_relative r t).symm.transport Three.round).trans (h A B a b)

theorem signed_monomial (d e : Diagram) (h : Monomial (Laurent.closed d.raw e.raw)) :
    Three.Unknotted (d.close e) :=
  transport (Three.signed_monomial h)

end Diagram

end Jones.Arborescent.Pillow.Geometry
