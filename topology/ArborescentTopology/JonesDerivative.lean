import ArborescentTopology.BranchBound
import Proofs.ConwayRawSplice

/-!
# The Jones logarithmic derivative from a framed bracket column
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.EvenFillings

open Topology unitInterval Diagram Raw Raw.Laurent Jones.TL₂.SecondOrder
open Raw.FamilyPoly (exponent grade close_track)

/-- V'(-1)/V(-1) for the diagram polynomial. -/
def derivative (v : Poly) : Rat := (Listing.linearTerm v : Rat) / value v

def phaseSlope (x y : Expr) (w : ℤ) : Rat :=
  ((3*w-(exponent x+exponent y) : ℤ) : Rat)/4

theorem derivative_formula {x y : Expr} {w : ℤ} {v : Poly}
    (h : Represents x y w v) (u : (pair x.col y.col).c = 1) :
    V.UnitVal (value v) ∧ derivative v = (pair x.col y.col).l - phaseSlope x y w := by
  let r := grade x + grade y + 2
  let d := exponent x + exponent y
  have t : jet (Laurent.norm r d (closed x y)) = pair x.col y.col :=
    (close_track _ _).value
  have c := h.moment r d (fun _ => 1)
  have l := h.moment r d id
  simp only [Int.mul_one] at c
  simp only [id,Laurent.linear] at l
  change _ = _ * value v at c
  have m : parity w * Laurent.sign (3*w-r) = 1 ∨ parity w * Laurent.sign (3*w-r) = -1 := by
    have := signs (3*w-r)
    unfold parity;split <;> grind
  unfold derivative phaseSlope
  rw [← t,moments,c,l] at u ⊢
  change ((parity w * Laurent.sign (3*w-r) * value v : ℤ) : Rat) = 1 at u
  have p := (Listing.taylor v).1
  rcases m with i|i
  · have a : value v = 1 := by rw [i,Int.one_mul] at u;exact_mod_cast u
    refine ⟨.inl a,?_⟩
    rw [i,a,p]
    unfold d
    push_cast
    ring
  have a : value v = -1 := by
    rw [i,Int.neg_one_mul] at u
    have e : -value v = 1 := by exact_mod_cast u
    omega
  refine ⟨.inr a,?_⟩
  rw [i,a,p]
  unfold d
  push_cast
  ring

end Jones.Arborescent.Pillow.Geometry.EvenFillings
