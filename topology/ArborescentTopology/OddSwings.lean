import ArborescentTopology.WingOrders

/-!
# Reading products of three and five successive interchanges
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

namespace Wing

variable {f : I → Bool → Plane} {i j : Bool} {a b u v : ℝ}

theorem Matches.swing (k : Matches f i a b) (_e : 0 < a) (_l : a < b)
    (low : -1 ≤ u) (mid : u < v) (up : v ≤ 1)
    (left : ahead i a b (if j then u else -u)) (right : ahead i a b (if j then -v else v))
    (crossing : ∀ q, u ≤ q → q ≤ v → (if j then ¬lower i a q else ¬upper i a b q)) :
    Swing f u v j j := by
  refine ⟨low,mid,up,?_,?_,?_⟩
  · intro t h
    cases j
    · exact sub_neg.mp ((k t).neg (by rw [h];exact left))
    exact sub_pos.mp ((k t).pos (by rw [h];exact left))
  · intro t h
    cases j
    · exact sub_pos.mp ((k t).pos (by rw [h];exact right))
    exact sub_neg.mp ((k t).neg (by rw [h];exact right))
  intro t r s y
  have p : ¬ ahead i a b (axisTime t) := fun h => (sub_pos.mp ((k t).pos h)).ne y
  have n : ¬ ahead i a b (-axisTime t) := fun h => (sub_neg.mp ((k t).neg h)).ne y.symm
  have c := crossing _ r s
  cases j
  · apply sub_neg.mp
    apply (k t).under _ |>.2
    cases i <;> simp only [ahead,upper,lower,ite_true,ite_false,Bool.false_eq_true] at p n c ⊢ <;> grind
  apply sub_pos.mp
  apply (k t).over _ |>.2
  cases i <;> simp only [ahead,upper,lower,ite_true,ite_false,Bool.false_eq_true] at p n c ⊢ <;> grind

variable {N : Type} {g : I → N → Plane} {p : Bool → N → Plane} {A : Tangle}

def countWord (i : Bool) (A : Tangle) := if i then A*A*A*A*A else A*A*A

theorem Matches.read (k : Matches f i a b) (e : 0 < a) (l : a < b) (_m : b < 1)
    (h : ∀ {u v j}, Swing f u v j j → Span g u v (p j) (p (!j)) A) :
    Span g (-1) 1 (p true) (p false) (countWord i A) := by
  cases i
  · have x : Swing f (-1) (-(a/2)) true true := by
      apply k.swing e l <;> grind [ahead,lower]
    have y : Swing f (-(a/2)) (a/2) false false := by
      apply k.swing e l <;> grind [ahead,upper]
    have z : Swing f (a/2) 1 true true := by
      apply k.swing e l <;> grind [ahead,lower]
    exact ((h x).mul (h y)).mul (h z)
  have w : Swing f (-1) (-((a+b)/2)) true true := by
    apply k.swing e l <;> grind [ahead,lower]
  have x : Swing f (-((a+b)/2)) (-(a/2)) false false := by
    apply k.swing e l <;> grind [ahead,upper]
  have y : Swing f (-(a/2)) (a/2) true true := by
    apply k.swing e l <;> grind [ahead,lower]
  have z : Swing f (a/2) ((a+b)/2) false false := by
    apply k.swing e l <;> grind [ahead,upper]
  have t : Swing f ((a+b)/2) 1 true true := by
    apply k.swing e l <;> grind [ahead,lower]
  exact ((((h w).mul (h x)).mul (h y)).mul (h z)).mul (h t)

end Wing

end Jones.Arborescent.Pillow.Geometry.Weave
