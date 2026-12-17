import ArborescentTopology.GridHorizontal

/-!
# Rows touching both exchanged columns and cells outside the strip
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch
open scoped Classical

namespace Sampling

variable {X Y T : Type} [MetricSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace T] [CompactSpace T]

variable {N : ℕ} {P Q : Index N → Space} {i j : Index N} {t u : I} {d : ℝ}

open Screen.Bracket Screen.Bracket.Model

variable {S : Set Bool} {b : Bool}

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

/-- Height tests for an exchange. Even modified crossing choices are allowed
if the ordered triple has no cycle and the two attachments are consistent. -/
structure Heights (i j : Index N) (o : Cell N → Bool) (z : Bool) : Prop where
  first : ∀ k, here k i → ¬here k j → o (k,j) = z
  second : ∀ k, ¬here k i → here k j → o (k,i) = !z
  free : ∀ k, ¬here k i → ¬here k j → Coherent (o (k,i)) (o (k,j)) z

theorem two_ends (a : here k i) (b : here k j) (m : i ≠ j) :
    k = i ∧ succ k = j ∨ k = j ∧ succ k = i := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> tauto

theorem turned_in (h : Columns P Q i j) (v : 1 < N) (a : here k i) (b : here k j) :
    rightTurn P k i = true ∧ rightTurn P k j = false := by
  rcases two_ends a b h.ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [rightTurn,revH,h.lt,h.lt.not_gt,(succ_ne v k).symm]

theorem paired_tops (v : 1 < N) (a : here k i) (b : here k j) (m : i ≠ j)
    (w : topTurn P k i = topTurn P k j) : revV P j = !(revV P i) := by
  rcases two_ends a b m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [topTurn,(succ_ne v k).symm] at w <;> rw [w,Bool.not_not]

theorem Columns.short (h : Columns P Q i j) (a : here k i) (b : here k j)
    (t : l ≠ i) (u : l ≠ j) : spanX P k l = false := by
  rw [spanX,decide_eq_false_iff_not]
  have g : ¬withinLeg (P i).1.1 (P j).1.1 (P l).1.1 := by
    rintro (⟨x,y⟩|⟨x,y⟩)
    · exact (h.far t u).elim x.not_gt y.not_gt
    exact h.lt.not_gt (x.trans y)
  rcases two_ends a b h.ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact g
  exact fun z => g (Or.symm z)

theorem Columns.exterior (h : Columns P Q i j) (k) (t : l ≠ i) (u : l ≠ j) (o S) :
    atTile P S o k l = atTile Q S o k l := by
  by_cases a : ¬here k i ∨ ¬here k j
  · simp only [atTile,h.turn a,h.top,h.revH a,h.revV,h.live,h.off (.inr ⟨t,u⟩)]
  obtain ⟨e,f⟩ := not_or.mp a
  have w : ¬here k l := by
    rcases two_ends (not_not.mp e) (not_not.mp f) h.ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp [here,t.symm,u.symm]
  simp [at_site w,← h.off (.inr ⟨t,u⟩),h.short (not_not.mp e) (not_not.mp f) t u,site]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
