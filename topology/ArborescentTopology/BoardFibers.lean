import ArborescentTopology.BoardSides

/-!
# All double points of the projected cable belong to the displayed plan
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

def PairAt {ι : Type} (D : Sampling.Plan ι) (x y : Source) :=
  ∃ j, (x = D.atMark (j,false) ∧ y = D.atMark (j,true)) ∨
    (x = D.atMark (j,true) ∧ y = D.atMark (j,false))

theorem Timing.same_base (g : Timing R u r c a d) (s t) {x y : Source}
    (j : origin x = origin y)
    (k : (cord r (rotation r c t) x).2.1 = (cord r (rotation r c t) y).2.1) :
    x = y ∨ PairAt (g.plan s t) x y := by
  by_cases q : x.1 = y.1
  · have l := source_of x
    rw [j,q,source_of] at l
    exact .inl l.symm
  obtain ⟨z,h,b⟩ := fundamental (origin y)
  have f : (movement r c t x.1 z).1 = (movement r c t y.1 z).1 := by
    rw [movement,movement,b,← j]
    rw [cord,cord,← j] at k
    exact k
  have v : (movement r c t false z).1 = (movement r c t true z).1 := by
    revert f q
    cases x.1 <;> cases y.1 <;> simp [eq_comm]
  obtain ⟨i,rfl⟩ := (g.fits.coincide t h).mp v
  have u := on_strand (j.trans b.symm)
  have w := on_strand b.symm
  refine .inr ⟨inr i,?_⟩
  rw [g.rowMark,g.columnMark,Twists.rowMark,Twists.columnMark]
  rcases cases_copy x.1 (rowCopy t i) with e|e <;>
    rcases cases_copy y.1 (rowCopy t i) with l|l
  · exact (q (e.trans l.symm)).elim
  · exact .inl ⟨by rwa [e] at u,by rwa [l] at w⟩
  · exact .inr ⟨by rwa [e] at u,by rwa [l] at w⟩
  exact (q (e.trans l.symm)).elim

theorem Timing.fibers (g : Timing R u r c a d) (s t) (v : Clear A u r)
    (x y : Source) (e : (Twists.drawing A r c t x).1 = (Twists.drawing A r c t y).1) :
    x = y ∨ PairAt (g.plan s t) x y := by
  rw [Twists.drawing,rail_at,rail_at] at e
  have l := v (cord r (rotation r c t) x) (cord r (rotation r c t) y)
    (normal_small g.fits.pos _ _ _) (normal_small g.fits.pos _ _ _) e
  rcases l with ⟨h,k⟩|k|k
  · exact g.same_base s t h k
  · obtain ⟨j,f,b⟩ := g.cross_pair s t k
    exact .inr ⟨j,.inl ⟨f,b⟩⟩
  obtain ⟨j,f,b⟩ := g.cross_pair s t k
  exact .inr ⟨j,.inr ⟨b,f⟩⟩

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
