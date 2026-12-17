import ArborescentTopology.CableTiming

/-!
# Successor comparisons within each double visit and between visits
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

variable (p : Timing R u r c a d)

include p

theorem Timing.range (v : Step n m) : instant u r c v ∈ Ico (0:ℝ) 2 := by
  rcases v with ⟨i,b⟩|j
  · have t := p.meet i b
    exact ⟨t.1.le,(t.2.trans p.fits.width).trans_le p.fits.upper⟩
  have t := p.zone j
  exact ⟨p.fits.lower.trans t.1.le,t.2.trans_le p.fits.upper⟩

theorem Timing.double (i : Visit n) :
    meetAt u r i false < meetAt u r i true := by
  simp [meetAt,sign,p.fits.pos]

theorem Timing.early (i : Visit n) (b) (j : Fin (m+1)) :
    meetAt u r i b < c j := (p.meet i b).2.trans (p.zone j).1

theorem Timing.unique : Function.Injective (instant u r c) := by
  rintro (⟨i,b⟩|j) (⟨k,e⟩|l) t
  · have v : i = k := p.clock.inj (le_antisymm
      (not_lt.mp fun y => (p.lt y e b).ne t.symm)
      (not_lt.mp fun y => (p.lt y b e).ne t))
    subst k
    cases b <;> cases e
    · rfl
    · exact ((p.double i).ne t).elim
    · exact ((p.double i).ne' t).elim
    rfl
  · exact ((p.early i b l).ne t).elim
  · exact ((p.early k e j).ne' t).elim
  exact congrArg inr (p.increase.injective t)

theorem Timing.right (i : Visit n) (j : Visit n) (b) :
    InFront (meetAt u r i false) (meetAt u r i true) (meetAt u r j b) := by
  rw [InFront,ite_eq_left (p.double i)]
  intro h k
  have w : i = j := p.clock.inj (le_antisymm
    (not_lt.mp fun l => (p.lt l _ _).not_gt h)
    (not_lt.mp fun l => (p.lt l _ _).not_gt k))
  subst j
  cases b <;> exact lt_irrefl _ (by assumption)

theorem Timing.follow (i j : Visit n) (b : Bool) (q : u i < u (R.cycle i)) :
    InFront (meetAt u r i true) (meetAt u r (R.cycle i) false) (meetAt u r j b) := by
  have l := p.clock.path i j
  rw [InFront,ite_eq_left q] at l
  rw [InFront,ite_eq_left (p.lt q _ _)]
  intro k v
  have o : u i < u j := lt_of_not_ge (fun e => ((p.le e b).2).not_gt k)
  exact ((p.le (not_lt.mp (l o)) b).1).not_gt v

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
