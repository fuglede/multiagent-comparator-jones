import ArborescentTopology.NetworkWires

/-!
# Crossing gates with independently specified height and direction
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

namespace Model

variable {n m : ℕ} {π : Equiv.Perm (Visit n)} {τ : Equiv.Perm (Visit m)}
    {s c : Fin n → Bool} {d : Fin m → Bool} {x : ℝ}

open Sum

variable {ι κ μ ν : Type}

/-- The first argument sets the orientation of the ordered pair of
reference directions. The second says whether the first strand is higher. -/
def pass (s h i j : Bool) (a b u v : ι) : Gate ι :=
  if h then .oriented s i j a b u v else .oriented (!s) j i b a v u

theorem pass_swap (s h i j : Bool) (a b u v : ι) :
    pass (!s) (!h) j i b a v u = pass s h i j a b u v := by
  cases h <;> simp [pass]

theorem pass_first (s h i j : Bool) (a b u v : ι) :
    pass (!s) h (!i) j u b a v = pass s h i j a b u v := by
  cases h <;> cases i <;> cases j <;> cases s <;> rfl

theorem pass_last (s h i j : Bool) (a b u v : ι) :
    pass (!s) h i (!j) a v u b = pass s h i j a b u v := by
  cases h <;> cases i <;> cases j <;> cases s <;> rfl

theorem map_pass (g : ι → κ) (s h i j : Bool) (a b u v : ι) :
    Gate.map g (pass s h i j a b u v) = pass s h i j (g a) (g b) (g u) (g v) := by
  cases h <;> simp only [pass,Part.Gate_oriented_map,Bool.false_eq_true,ite_true,ite_false]

theorem Part.relabel {A B : PatchList ι n} (e : Equiv.Perm (Fin n))
    (p : (A.map (Gate.map (Sum.map id e))).Perm B) : Same (patch A) (patch B) :=
  Same.rename e p

def above (s x y z i j k : Bool) (a b c d e f : ι) : PatchList ι 3 :=
  [pass s x i j (inl a) (inl b) (inr 0) (inr 1),
    pass s y i k (inr 0) (inl c) (inl d) (inr 2),
    pass s z j k (inr 1) (inr 2) (inl e) (inl f)]

def below (s x y z i j k : Bool) (a b c d e f : ι) : PatchList ι 3 :=
  [pass s z j k (inl b) (inl c) (inr 0) (inr 1),
    pass s y i k (inl a) (inr 1) (inr 2) (inl f),
    pass s x i j (inr 2) (inr 0) (inl d) (inl e)]

def Through (ι : Type) (x y z : Bool) :=
  ∀ (s i j k : Bool) (a b c d e f : ι),
    Part.Same (Part.patch (above s x y z i j k a b c d e f))
      (Part.patch (below s x y z i j k a b c d e f))

theorem through_sorted (ι : Type) : Through ι true true true :=
  fun s i j k a b c d e f => Part.Same.three s i j k a b c d e f

end Model

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
