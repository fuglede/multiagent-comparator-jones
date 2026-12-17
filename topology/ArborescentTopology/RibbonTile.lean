import ArborescentTopology.RibbonSum

/-!
# Removing either passage through a crossing independently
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

variable [Fintype α]

/-- The two flags record whether a passage has already been removed.
An unused input has one fixed color, so its sum introduces no factor. -/
def tile (Q : Block α) (z : Pair α) (i j : Bool) (a b c d : Pair α) :=
  if i then
    if j then same z a * same z b else same z a * same b d
  else
    if j then same a c * same z b else Q a b c d

variable {Q : Block α}

theorem left_step (p : Sliding Q) (z) (j : Bool) (b c d : Pair α) :
    ∑ a, cup a * tile Q z false j a b c d =
      ∑ a, cup c * tile Q z true j a b c d := by
  cases j
  · simp only [tile,Bool.false_eq_true,ite_true,ite_false,p.left]
    simp [same,Finset.sum_ite_eq]
  simp [tile,same]

theorem right_step (p : Sliding Q) (z) (i : Bool) (a c d : Pair α) :
    ∑ b, cup b * tile Q z i false a b c d =
      ∑ b, cup d * tile Q z i true a b c d := by
  cases i
  · simp only [tile,Bool.false_eq_true,ite_true,ite_false,p.right]
    simp [same,mul_comm]
  simp [tile,same]

omit [Fintype α] in
theorem tile_congr (Q : Block α) (z) (i j : Bool) (a b c d u v : Pair α)
    (p : i = false → u = c) (q : j = false → v = d) :
    tile Q z i j a b u v = tile Q z i j a b c d := by
  cases i <;> cases j <;> simp [tile,p,q]

def factor (Q : ι → Block α) (z : Pair α) (o : ι × Bool → Option (ι × Bool))
    (S : Set (ι × Bool)) (f : Option (ι × Bool) → Pair α) (i : ι) :=
  tile (Q i) z (decide ((i,false) ∈ S)) (decide ((i,true) ∈ S))
    (f (some (i,false))) (f (some (i,true))) (f (o (i,false))) (f (o (i,true)))

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
