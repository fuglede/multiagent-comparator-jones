import Proofs.FourStrandLineJet

/-!
# Consecutive monotone single powers joined by jumps of magnitude three

For each boundary condition compute the constant and linear terms in x = 1/y
of the sum over internal zero states. The index of 'transfer' counts internal
edges. A group of n positions has n - 1 such edges.
-/

namespace Jones.TL₄.Line.Spacing

open Lean.Grind
abbrev Jet := MatrixTraceDerivatives.FirstJet Int
open BurauNormalForm (Matrix)

def X : Jet := ⟨0,1⟩

def step : Matrix Jet := ⟨1,-1,1,-X⟩
def boundary : Matrix Jet := ⟨1,1,1,X⟩

def transfer : Nat → Matrix Jet
  | 0 => boundary
  | n+1 => step * transfer n

def alternating : Nat → Int
  | 0 => 1
  | n+1 => -alternating n

theorem alternating_unit (n : Nat) : alternating n = 1 ∨ alternating n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [alternating]; omega

private def symm (s a b c d e f : Int) : Matrix Jet :=
  ⟨⟨s*a,s*b⟩,⟨s*c,s*d⟩,⟨s*c,s*d⟩,⟨s*e,s*f⟩⟩

def rowOne (s h : Int) := symm s 1 (-2*h) 1 (-h) 0 (h+1)
def rowTwo (s h : Int) := symm s 0 (-h) 1 (-(2*h+1)) 1 (-h)
def rowThree (s h : Int) := symm s (-1) (h+1) 0 (-(h+1)) 1 (-(2*h+2))

private theorem step_formula (a b c d e f g h : Int) :
    step * (⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩ : Matrix Jet) =
    (⟨⟨a-e,b-f⟩,⟨c-g,d-h⟩,⟨a,b-e⟩,⟨c,d-g⟩⟩ : Matrix Jet) := by
  change (⟨⟨1*a+(-1)*e, 1*b+0*a+((-1)*f+0*e)⟩,
    ⟨1*c+(-1)*g, 1*d+0*c+((-1)*h+0*g)⟩,
    ⟨1*a+0*e,1*b+0*a+(0*f+(-1)*e)⟩,
    ⟨1*c+0*g,1*d+0*c+(0*h+(-1)*g)⟩⟩ : Matrix Jet) = _
  congr 1 <;> congr 1 <;> grind

private theorem next_one (s h : Int) : step * rowOne s h = rowTwo s h := by
  unfold rowOne rowTwo symm
  rw [step_formula]
  congr 1 <;> congr 1 <;> grind

private theorem next_two (s h : Int) : step * rowTwo s h = rowThree s h := by
  unfold rowTwo rowThree symm
  rw [step_formula]
  congr 1 <;> congr 1 <;> grind

private theorem next_three (s h : Int) : step * rowThree s h = rowOne (-s) (h+1) := by
  unfold rowThree rowOne symm
  rw [step_formula]
  congr 1 <;> congr 1 <;> grind

theorem transfer_table (h : Nat) :
    transfer (3*h) = rowOne (alternating h) h ∧
    transfer (3*h+1) = rowTwo (alternating h) h ∧
    transfer (3*h+2) = rowThree (alternating h) h := by
  have a : transfer (3*h) = rowOne (alternating h) h := by
    induction h with
    | zero => rfl
    | succ h ih =>
      rw [show 3*(h+1)=3*h+3 by omega, transfer, transfer, transfer, ih,
        next_one, next_two, next_three, alternating, Int.natCast_succ]
  refine ⟨a, ?_, ?_⟩
  · rw [transfer,a,next_one]
  · rw [transfer,transfer,a,next_one,next_two]

/-- Classify all cancellations in the absence of exterior contacts. -/
theorem cancels (edges : Nat) :
    ((transfer edges).a.value = 0 ↔ edges % 3 = 1) ∧
    ((transfer edges).a.value = 0 ∧ (transfer edges).a.slope = 0 ↔ edges = 1) := by
  let h := edges/3
  obtain ⟨a,b,c⟩ := transfer_table h
  have sign := alternating_unit h
  have cases : edges = 3*h ∨ edges = 3*h+1 ∨ edges = 3*h+2 := by omega
  rcases cases with e|e|e <;> rw [e] <;> first | rw [a] | rw [b] | rw [c]
  all_goals
    rcases sign with z|z <;> simp [rowOne,rowTwo,rowThree,symm,z] <;> omega

/-- At one edge the missing coefficient is exactly -1 in degree two. -/
theorem pair_exact {K : Type} [CommRing K] (x : K) :
    1 + (-(1+x*x)) = -(x*x) := by grind

end Jones.TL₄.Line.Spacing
