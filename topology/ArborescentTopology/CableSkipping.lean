import ArborescentTopology.CableValue

/-!
# Deleting visits in a cyclic list without changing the order of the retained marks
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

variable {R : Route n} {D : Sampling.Plan (Event n m)}
    {g : Event n m × Bool → Source} {k : Event n m → Bool}

def which (b : Bool) (i : Visit n) := if i.2 then b else !b

def retained (b : Bool) (i : Visit n) : Step n m := inl (i,which b i)

theorem at_retained (g : Event n m × Bool → Source) (b : Bool) (i : Visit n) :
    times g b (retained b i) = turnBack b (paths g b i).2 := by
  rcases i with ⟨i,_|_⟩ <;> simp [times,retained,encounter,which,paths,diag]

def Reaches (g : Event n m × Bool → Source) (b : Bool) (z : Step n m) (i : Visit n) :=
  ∀ j, CircuitOrder.dist (times g b z) (times g b (retained b i)) ≤
    CircuitOrder.dist (times g b z) (times g b (retained b j))

variable {b : Bool} {z y : Step n m} {i : Visit n}

theorem InOrder.hit (p : InOrder R g) (e : R.advance z = retained b i) :
    Reaches g b z i := by
  intro j
  rw [← e]
  exact p b z _

theorem InOrder.skip (p : InOrder R g) (h : Places D g k) (e : R.advance z = y)
    (u : ∀ j, y ≠ retained b j) (q : Reaches g b y i) : Reaches g b z i := by
  have t (j) : CircuitOrder.dist (times g b z) (times g b y) <
      CircuitOrder.dist (times g b z) (times g b (retained b j)) := by
    refine lt_of_le_of_ne (by rw [← e];exact p _ _ _) ?_
    intro r
    have d := congrArg phase r
    rw [CircuitOrder.value,CircuitOrder.value] at d
    exact u j (h.unique_time b (sub_left_inj.mp d))
  intro j
  have l := q j
  rwa [subtract (t i),subtract (t j),sub_le_sub_iff_right] at l

theorem InOrder.reach_first (p : InOrder R g) (h : Places D g k)
    (e : R.advance z = inl (i,false)) : Reaches g b z i := by
  cases t : which b i
  · exact p.hit (by rw [e,retained,t])
  refine p.skip h e ?_ (p.hit ?_)
  · intro j a
    have d := Sum.inl.inj a
    have r : i = j := congrArg Prod.fst d
    subst j
    exact Bool.false_ne_true ((congrArg Prod.snd d).trans t)
  rw [retained,t]
  rfl

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
