import ArborescentTopology.TangleClasses

/-!
# Five braid relations turn the extremal word into a torus braid
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

theorem five_moves {S : Type} [Semigroup S] {x y : S} (a : x*y*x = y*x*y) :
    x*x*y*x*x*x*y*x*x = y*x*y*x*y*x*y*x*y := by
  have b (z : S) : x*(y*(x*z)) = y*(x*(y*z)) := by
    simpa only [mul_assoc] using congrArg (· * z) a
  rw [mul_assoc] at a
  have c := a
  rw [mul_assoc] at c
  simp only [mul_assoc]
  rw [b (x*(x*(y*(x*x)))),b (y*(x*(x*(y*(x*x))))),b x,← b (x*(y*x)),c]

theorem closed_moves (x y : Tangle) (a : x*y*x = y*x*y) :
    sew (x*x*x*y) (x*x*x*x*x*y) =
      sew (x*y) (x*y*(x*y)*(x*y)*(x*y)) := by
  calc
    _ = sew (x*x*x*y) ((x*x)*(x*x*x*y)) := by simp only [mul_assoc]
    _ = sew (x*x*x*y) ((x*x*x*y)*(x*x)) := by rw [← sew_assoc,sew_comm]
    _ = sew x (x*x*y*x*x*x*y*x*x) := by simp only [mul_assoc,sew_assoc]
    _ = sew x (y*x*y*x*y*x*y*x*y) := by rw [five_moves a]
    _ = _ := by simp only [mul_assoc,sew_assoc]

def oddWord (b : Bool) :=
  let x := letter b
  let y := letter (!b)
  sew (x*x*x*y) (x*x*x*x*x*y)

def torusWord (b : Bool) :=
  let p := letter b * letter (!b)
  sew p (p*p*p*p)

theorem braid_reduction (b : Bool) : oddWord b = torusWord b :=
  closed_moves _ _ (relation b)

end Jones.Arborescent.Pillow.Geometry.Weave
