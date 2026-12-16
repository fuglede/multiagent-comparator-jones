import ArborescentTopology.TwiceLongitude

/-!
# The two fillings have identical oriented smoothings
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

open Diagram.Flow

/-- At each tile choose the matching joining incoming strands to
outgoing strands. For a fitted crossing exactly one resolution works. -/
def smoothAt (f : Flow) : Bool := f.1.1 != f.1.2

theorem smoothing_rule : ∀ f : Flow, Wiring.x.fits f → ∀ i : Bool,
    (if i then Wiring.v else Wiring.h).fits f ↔ i = smoothAt f := by decide

def seifert : (d : Diagram) → Flow → d.State
  | .horizontal, _ | .vertical, _ => ()
  | .tile _, f => smoothAt f
  | .turn d, f => seifert d (pullTurn f)
  | .translate k d, f => seifert d (Flow.translate k f)
  | .sum d e, f =>
    (seifert d (left d.wires e.wires f),seifert e (right d.wires e.wires f))

def resolved (d : Diagram) (f : Flow) := d.resolve (seifert d f)

theorem resolved_oriented (d : Diagram) (f : Flow) (k : d.wires.fits f) :
    Oriented (resolved d f) f 0 := by
  induction d generalizing f with
  | horizontal => exact .horizontal k
  | vertical => exact .vertical k
  | tile i =>
    have t := (smoothing_rule f k (smoothAt f)).mpr rfl
    change Oriented (if smoothAt f then .vertical else .horizontal) f 0
    cases e : smoothAt f <;> rw [e] at t
    · exact .horizontal t
    exact .vertical t
  | turn d ih => exact .turn (ih _ (d.wires.turn_fit _ k).1)
  | translate z d ih =>
    exact .translate z (ih _ (d.wires.translate_fit _ _ _ k).1)
  | sum d e ih jh =>
    obtain ⟨l,r,_⟩ := d.wires.sum_fit e.wires _ k
    exact .sum (ih _ l) (jh _ r)

theorem state_exponent (d : Diagram) (f : Flow) :
    d.power (seifert d f) = d.signedCount f := by
  induction d generalizing f with
  | horizontal | vertical => rfl
  | tile i =>
    obtain ⟨⟨a,b⟩,s⟩ := f
    cases i <;> cases a <;> cases b <;> rfl
  | turn d ih => exact ih _
  | translate _ d ih => exact ih _
  | sum d e ih jh =>
    exact congrArg₂ Int.add (ih (left d.wires e.wires f)) (jh (right d.wires e.wires f))

def circles (d e : Diagram) :=
  let f := d.wires.arrows e.wires
  smoothing d e (seifert d f) (seifert e (mate f))

theorem oriented_circles {d e : Diagram} (h : SingleCycle d e) :
    let f := d.wires.arrows e.wires
    Writhe (resolved d f) (resolved e (mate f)) 0 ∧
    (Resolution.parts (circles d e)).Finite ∧
    d.power (seifert d f) + e.power (seifert e (mate f)) = writhe d e := by
  obtain ⟨a,b⟩ := Wiring.oriented _ _ h
  exact ⟨⟨_,_,_,resolved_oriented _ _ a,resolved_oriented _ _ b,rfl⟩,
    (smoothing_components ..).1,congrArg₂ Int.add (state_exponent ..) (state_exponent ..)⟩

theorem fixed_smoothing (f : Flow) : resolved (box false) f = resolved (box true) f := rfl

theorem common_circles (d : Diagram) : circles d (box false) = circles d (box true) := rfl

theorem one_switch {d : Diagram} (h : d.raw.vec = eta) :
    circles d (box false) = circles d (box true) ∧
      (Resolution.parts (circles d (box false))).Finite ∧
      writhe d (box true) = writhe d (box false) - 2 := by
  refine ⟨common_circles d,(oriented_circles (one_cycle h false)).2.1,?_⟩
  rw [writhe_split h,writhe_split h,show writhe .horizontal (box true) = -2 by rfl,
    show writhe .horizontal (box false) = 0 by rfl]
  omega

end Jones.Arborescent.Pillow.Geometry.EvenFillings
