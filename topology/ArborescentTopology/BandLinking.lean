import ArborescentTopology.MixedCrossing

/-!
# The contribution of a band switch to the signed crossing formula for linking
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Ribbon

open Topology unitInterval Patch SumBall Diagram

open Diagram.Flow

def orientedChord (i : Bool) (s : I) (forward : Bool) :=
  if forward then chord i s else -(chord i s)

def orientedArea (i a b : Bool) :=
  if height i 0 > height i 1 then det2 (orientedChord i 0 a) (orientedChord i 1 b)
    else det2 (orientedChord i 1 b) (orientedChord i 0 a)

def directionSign (b : Bool) : ℤ := if b then 1 else -1

theorem oriented_value (i a b : Bool) :
    orientedArea i a b = ((mixedSign i * directionSign a * directionSign b : ℤ) : ℝ) / 96 := by
  simp only [orientedArea,orientedChord,above,(chords i).1,(chords i).2]
  cases i <;> cases a <;> cases b <;>
    norm_num [det2,switch.1,switch.2,directionSign]

def localSign (i a b : Bool) : ℤ := if 0 < orientedArea i a b then 1 else -1

theorem sign_product (i a b : Bool) :
    localSign i a b = mixedSign i * directionSign a * directionSign b := by
  unfold localSign
  rw [oriented_value]
  cases i <;> cases a <;> cases b <;> norm_num [switch.1,switch.2,directionSign]

def passages (v : List Bool) := (v.map directionSign).sum

/-- Count mixed crossings for ordered pairs of passages. The first
cycle uses the band core and the push-off of the second uses the
disjoint parallel arc. -/
def mixedSum (i : Bool) (v w : List Bool) :=
  (v.map fun a => (w.map fun b => localSign i a b).sum).sum

theorem all_signs (i : Bool) (v w : List Bool) :
    mixedSum i v w = mixedSign i * passages v * passages w := by
  have t (a : Bool) : (w.map fun b => localSign i a b).sum =
      mixedSign i * directionSign a * passages w := by
    induction w with
    | nil => simp [passages]
    | cons b w h =>
      simp only [List.map_cons,List.sum_cons,sign_product]
      simp only [sign_product] at h
      rw [h]
      simp only [passages,List.map_cons,List.sum_cons]
      ring
  induction v with
  | nil => simp [mixedSum,passages]
  | cons a v h =>
    simp only [mixedSum,List.map_cons,List.sum_cons]
    rw [t,← mixedSum,h]
    simp only [passages,List.map_cons,List.sum_cons]
    ring

theorem change_in_linking (s rest k l : ℤ) (v w : List Bool)
    (a : 2*k = rest + s*mixedSum false v w) (b : 2*l = rest + s*mixedSum true v w) :
    l = k + s*passages v*passages w := by
  rw [all_signs,switch.1] at a
  rw [all_signs,switch.2] at b
  linarith

open Band

/-- Mixed crossing counts outside this crossing ball are common
to both diagrams. The local sign s allows either chart orientation.
The perfectness and the global Seifert surface remain separate. -/
structure Counts (n : ℕ) where
  form : Bool → Form (Fin n)
  visits : Band.Lattice (Fin n) → List Bool
  orientation : ℤ
  unit : V.UnitVal orientation
  outside : Form (Fin n)
  sum : ∀ i x y, 2 * form i x y =
    outside x y + orientation * mixedSum i (visits x) (visits y)
  linear : Bilinear (form false)
  additive : Functional (passages ∘ visits)

namespace Counts
variable {n : ℕ} (u : Counts n)

theorem twist (x y : Band.Lattice (Fin n)) :
    u.form true x y = u.form false x y + u.orientation * passages (u.visits x) *
      passages (u.visits y) :=
  change_in_linking _ _ _ _ _ _ (u.sum false x y) (u.sum true x y)

theorem sym_change :
    Change (symmetrize (u.form false)) (symmetrize (u.form true))
      (passages ∘ u.visits) u.orientation := changed u.twist

theorem congruence (p : ∀ i, Perfect (symmetrize (u.form i))) :
    Congruent (symmetrize (u.form false)) (symmetrize (u.form true)) :=
  congruent (sym_even u.linear) u.sym_change (p false _ u.additive) (p true _ u.additive)

theorem same_signature (p : ∀ i, Perfect (symmetrize (u.form i))) :
    signature (symmetrize (u.form false)) = signature (symmetrize (u.form true)) :=
  invariant (u.congruence p)

end Counts

end Jones.Arborescent.Pillow.Geometry.Ribbon
