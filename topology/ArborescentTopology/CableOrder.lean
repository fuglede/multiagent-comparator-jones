import ArborescentTopology.CableEdges

/-!
# Translating the forward itinerary to the two opposite orientations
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

def times (g : Event n m × Bool → Source) (b : Bool) (i : Step n m) :=
  turnBack b (g (encounter (i,b))).2

def InOrder (R : Route n) (g : Event n m × Bool → Source) :=
  ∀ b, Next (times g b) R.advance

theorem around (i : Event n m × Bool) : encounter (position i,copy i) = i :=
  lookup.symm_apply_apply i

theorem owner_at (i : Step n m) (b : Bool) : copy (encounter (i,b)) = b :=
  congrArg Prod.snd (lookup.apply_symm_apply (i,b))

theorem Places.unique_time (h : Places D g k) (b : Bool) :
    Function.Injective (times g b) := by
  intro i j w
  have t := (turnBack b).injective w
  have v := h.inj (Prod.ext (by rw [h.owner,h.owner,owner_at,owner_at]) t)
  exact congrArg Prod.fst (lookup.symm.injective v)

theorem InOrder.surjective (p : InOrder R g) (h : Places D g k) :
    Function.Surjective (R.advance (m:=m)) :=
  range_eq_univ.mp ((p false).all (h.unique_time false) (Set.range_nonempty _)
    (fun j _ => mem_range_self j))

def directedOrder (g : Event n m × Bool → Source) (b : Bool) :=
  if b then (order g).symm else order g

theorem Places.compare (h : Places D g k) (i : Event n m × Bool) :
    let b := copy i
    let j := directedOrder g b i
    copy j = b ∧ ∀ l, CircuitOrder.dist (times g b (position i)) (times g b (position j)) ≤
      CircuitOrder.dist (times g b (position i)) (times g b l) := by
  have t (b : Bool) : Sampling.Follows (fun z => ((g z).1,turnBack b (g z).2))
      (directedOrder g b) := by
    cases b
    · exact order_spec h.inj
    exact (order_spec h.inj).rewind
  let j := directedOrder g (copy i) i
  have l : copy j = copy i := (h.owner j).symm.trans (((t _) i).1.trans (h.owner i))
  refine ⟨l,fun w => ?_⟩
  have u := ((t (copy i)) i).2 (encounter (w,copy i)) (by
    simp only [h.owner,owner_at])
  have z : encounter (position j,copy i) = j := by rw [← l,around]
  simp only [times,around]
  rw [z]
  exact u

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
