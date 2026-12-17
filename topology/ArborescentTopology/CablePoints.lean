import ArborescentTopology.CableMarks

/-!
# Actual times of both branches of every crossing on the two copies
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

open Cabling Cabling.Twists

variable {R : Route n} {u : Visit n → ℝ} {a d r : ℝ} {c : Fin (m+1) → ℝ}

variable {i j : Visit n} {b e : Bool}

variable {s : Fin n → Bool} {t : Fin (m+1) → Bool} {A : Frame} {w : Space}

def squareRow (u : Visit n → ℝ) (r : ℝ) (i : Fin n) (b e : Bool) :=
  strandAt b (meetAt u r (i,false) (!e))

def squareCol (u : Visit n → ℝ) (r : ℝ) (i : Fin n) (b e : Bool) :=
  strandAt e (meetAt u r (i,true) b)

variable (p : Timing R u r c a d) (s : Fin n → Bool) (t : Fin (m+1) → Bool)

theorem Timing.squareRow (i : Fin n) (b e : Bool) :
    (p.plan s t).atMark (inl (i,b,e),false) = Ribbon.squareRow u r i b e := rfl

theorem Timing.squareCol (i : Fin n) (b e : Bool) :
    (p.plan s t).atMark (inl (i,b,e),true) = Ribbon.squareCol u r i b e := rfl

theorem Timing.rowMark (i : Fin (m+1)) :
    (p.plan s t).atMark (inr i,false) = Twists.rowMark c t i := by
  simp [plan,Sampling.sides,marksAt,axes,copy,position,instant,Twists.rowMark]

theorem Timing.columnMark (i : Fin (m+1)) :
    (p.plan s t).atMark (inr i,true) = Twists.columnMark c t i := by
  simp [plan,Sampling.sides,marksAt,axes,copy,position,instant,Twists.columnMark]

theorem Timing.strip_cross (j : Fin (m+1)) (l : DiagonalOn A w r a d) :
    let D := p.plan s t
    LinearCross (Twists.drawing A r c t) (D.atMark (inr j,false)) (D.atMark (inr j,true))
      (D.east (inr j)) (D.north (inr j)) (D.over (inr j)) := by
  simp only [p.rowMark,p.columnMark]
  exact (p.fits.strip l t).cross j

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
