import ArborescentTopology.BoardBranches

/-!
# The projected cable has the prescribed linear crossing charts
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

variable {x y : ℝ} {z z' : Angle} {p q : Normal} {P : Plane} {h l : ℝ}

variable {j₀ : Fin n} {o : Bool}

theorem Timing.square_cross (g : Timing R u r c a d) (s : Fin n → Bool) (t) (i : Fin n) (b e : Bool)
    (k : Square A (u (i,false)) (u (i,true)) r (s i)) :
    let D := g.plan s t
    let j : Event n m := inl (i,b,e)
    LinearCross (Twists.drawing A r c t) (D.atMark (j,false)) (D.atMark (j,true))
      (D.east j) (D.north j) (D.over j) := by
  obtain ⟨P,h,l,v,y,j,q⟩ := k
  have H := g.horizontal v t b e
  have V := g.vertical y t b e
  simp only [g.squareRow,g.squareCol]
  refine ⟨P.1-sign e*r,P.2+sign b*r,1,1,one_pos,one_pos,?_,?_,?_⟩
  · filter_upwards [H] with x w
    rw [w,mul_one]
    rfl
  · filter_upwards [V] with x w
    rw [w,mul_one]
    rfl
  have x := H.self_of_nhds
  have z := V.self_of_nhds
  rw [shift_zero] at x z
  rw [x,z]
  exact ⟨j,q⟩

theorem Timing.charts (g : Timing R u r c a d) (s : Fin n → Bool) (t)
    (k : ∀ i, Square A (u (i,false)) (u (i,true)) r (s i)) (l : DiagonalOn A w r a d) :
    let D := g.plan s t
    ∀ j, LinearCross (Twists.drawing A r c t) (D.atMark (j,false)) (D.atMark (j,true))
      (D.east j) (D.north j) (D.over j) := by
  rintro D (⟨i,b,e⟩|j)
  · exact g.square_cross s t i b e (k i)
  exact g.strip_cross s t j l

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
