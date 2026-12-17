import ArborescentTopology.CableRoute

/-!
# Putting the crossings in order along the original direction on both copies
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set
open scoped Classical

namespace Bracket
namespace Model
namespace Ribbon

variable {x : ℝ} {α ι κ : Type}

open Sum Sampling

variable {n m : ℕ}

open Patch CircuitOrder

/-- Along either copy a visit passes two parallel strands in order.
The second coordinate here distinguishes the first and second encounters. -/
abbrev Step (n m : ℕ) := (Visit n × Bool) ⊕ Fin (m+1)

def position : Event n m × Bool → Step n m
  | (inl (i,c,_),true) => inl ((i,true),c)
  | (inl (i,_,d),false) => inl ((i,false),!d)
  | (inr j,_) => inr j

def encounter : Step n m × Bool → Event n m × Bool
  | (inl ((i,true),a),b) => (inl (i,a,b),true)
  | (inl ((i,false),a),b) => (inl (i,b,!a),false)
  | (inr j,b) => (inr j,b)

def lookup : (Event n m × Bool) ≃ (Step n m × Bool) where
  toFun i := (position i,copy i)
  invFun := encounter
  left_inv := by
    rintro (⟨⟨i,c,d⟩|j,b⟩)
    · cases b <;> simp [position,copy,encounter]
    rfl
  right_inv := by
    rintro (⟨⟨⟨i,v⟩,a⟩|j,b⟩)
    · cases v <;> simp [position,copy,encounter]
    rfl

def pick : Sockets n → Step n m
  | none => inr 0
  | some i => inl (i,false)

def Route.advance (R : Route n) : Step n m → Step n m
  | inl (i,false) => inl (i,true)
  | inl (i,true) => pick (R.after i)
  | inr j => Fin.lastCases (pick R.first) (fun k => inr k.succ) j

theorem Route.on_row (R : Route n) (j : Fin m) :
    R.advance (inr j.castSucc) = inr j.succ := by
  simp [advance]

theorem Route.returning (R : Route n) :
    R.advance (inr (Fin.last m)) = pick R.first := by
  simp [advance]

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
