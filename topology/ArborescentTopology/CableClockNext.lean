import ArborescentTopology.CableTimes

/-!
# Inserting the twists between the last and first marked visits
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

theorem Timing.last (i : Visit n) (q : ¬u i < u (R.cycle i)) (j : Step n m) :
    InFront (meetAt u r i true) (c 0) (instant u r c j) := by
  rw [InFront,ite_eq_left (p.early i true 0)]
  rcases j with ⟨j,b⟩|j
  · have l := p.clock.path i j
    rw [InFront,ite_eq_right q] at l
    exact fun h => (((p.le (not_lt.mp l.1) b).2).not_gt h).elim
  exact fun _ => (p.increase.monotone (Fin.zero_le j)).not_gt

theorem Timing.twists (k : Fin m) (j : Step n m) :
    InFront (c k.castSucc) (c k.succ) (instant u r c j) := by
  rw [InFront,ite_eq_left (p.increase (Fin.castSucc_lt_succ (i:=k)))]
  rcases j with ⟨i,b⟩|j
  · exact fun h => ((p.early i b k.castSucc).not_gt h).elim
  intro l t
  have v := p.increase.lt_iff_lt.mp l
  have w := p.increase.lt_iff_lt.mp t
  change k.val < j.val at v
  change j.val < k.val+1 at w
  omega

theorem Timing.wraps (j : Step n m) :
    InFront (c (Fin.last m)) (instant u r c (pick R.first)) (instant u r c j) := by
  have w (v : Step n m) : instant u r c v ≤ c (Fin.last m) := by
    rcases v with ⟨i,b⟩|k
    · exact (p.early ..).le
    exact p.increase.monotone (Fin.le_last k)
  rw [InFront,ite_eq_right (not_lt.mpr (w _))]
  refine ⟨(w j).not_gt,?_⟩
  cases t : R.first with
  | none =>
    rcases j with ⟨i,b⟩|j
    · exact (R.found i t).elim
    exact (p.increase.monotone (Fin.zero_le j)).not_gt
  | some i =>
    rcases j with ⟨j,b⟩|j
    · exact ((p.le (p.clock.head _ t j) b).1).not_gt
    exact (p.early i false j).not_gt

theorem Timing.next : Next (phase ∘ instant u r c) R.advance := by
  intro i j
  apply (inFront (p.range i) (p.range (R.advance i)) (p.range j)).mpr
  rcases i with ⟨i,_|_⟩|i
  · rcases j with ⟨j,b⟩|j
    · exact p.right i j b
    change InFront (meetAt u r i false) (meetAt u r i true) (c j)
    rw [InFront,ite_eq_left (p.double i)]
    exact fun _ => (p.early i true j).not_gt
  · rw [Route.advance,Route.after]
    by_cases v : u i < u (R.cycle i)
    · rw [ite_eq_right (mt (p.clock.last i).mp (not_not.mpr v))]
      rcases j with ⟨j,b⟩|j
      · exact p.follow i j b v
      change InFront (meetAt u r i true) (meetAt u r (R.cycle i) false) (c j)
      rw [InFront,ite_eq_left (p.lt v _ _)]
      exact fun _ => (p.early _ _ j).not_gt
    rw [ite_eq_left ((p.clock.last i).mpr v)]
    exact p.last i v j
  cases i using Fin.lastCases with
  | last => rw [R.returning];exact p.wraps j
  | cast i => rw [R.on_row];exact p.twists i j

end Ribbon
end Model
end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
