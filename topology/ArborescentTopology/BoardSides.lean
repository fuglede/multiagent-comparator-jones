import ArborescentTopology.BoardCharts

/-!
# Recovering the strand names from a projected intersection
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

def cord (r : ℝ) (F : Angle → Angle) (z : Source) : Normal :=
  (origin z,normalAt r F z.1 (origin z))

theorem cord_bound (k : 0 < r) (F) (z : Source) :
    |(cord r F z).2.1| ≤ r := by
  have t := normal_small k F z.1 (origin z)
  rw [Prod.dist_eq,max_le_iff] at t
  simpa [cord,Real.dist_eq] using t.1

theorem on_strand {z : Source} (v : origin z = phase x) : z = strandAt z.1 x := by
  rw [strandAt,← v,source_of]

theorem Timing.constant (g : Timing R u r c a d) (i : Visit n) (t)
    (y : ℝ) (k : |y| ≤ r) {z : Source} (e : origin z = phase (u i+y)) :
    (cord r (rotation r c t) z).2.1 = sign z.1*r := by
  have v : u i+y ∈ Ioo (0:ℝ) a := by
    obtain ⟨l,w⟩ := abs_le.mp k
    constructor <;> linarith [g.space.left i,g.space.right i]
  rw [cord,e,flat_normal _ _ _ _ (g.fits.initial v t)]

variable {v : Source}

theorem Timing.cross_pair (g : Timing R u r c a d) (s t) {y : Source}
    (k : CrossPair u (cord r (rotation r c t) v) (cord r (rotation r c t) y)) :
    ∃ j, v = (g.plan s t).atMark (j,false) ∧ y = (g.plan s t).atMark (j,true) := by
  obtain ⟨i,p,q⟩ := k
  have e := g.constant (i,true) t _ (cord_bound g.fits.pos _ _) q
  rw [sub_eq_add_neg] at p
  have b := g.constant (i,false) t _ (by rw [abs_neg];exact cord_bound g.fits.pos _ _) p
  rw [e] at p
  rw [b] at q
  refine ⟨inl (i,v.1,y.1),?_,?_⟩
  · rw [g.squareRow,Ribbon.squareRow,meetAt,show sign (!y.1) = -sign y.1 by
      cases y.1 <;> simp [sign],neg_mul]
    exact on_strand p
  rw [g.squareCol,Ribbon.squareCol]
  exact on_strand q

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
