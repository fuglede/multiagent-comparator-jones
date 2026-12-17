import ArborescentTopology.WindowOffset

/-!
# No exterior visit intervenes between two interior visits on an end leg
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

variable {s : Axis} {C : Index N → Space} {ρ : ℝ} {n : ℕ} {k l : Index N}

variable {W V : Set (Index N)} {a : Cell N} {c f : Cell N → Bool} {L : List (Cell N)}

variable {x y z : Cross P S × Bool} {r : ℝ} {a₁ a₂ a₃ : ℤ}

def BothIn (W : Set (Index N)) (x : Cross P S × Bool) :=
  x.1.val.1 ∈ W ∧ x.1.val.2 ∈ W

theorem BothIn.index (t : BothIn W x) : atIndex x ∈ W := by
  rw [atIndex]
  split
  · exact t.2
  exact t.1

theorem Packed.middle (g : Packed W P s) (a : i ∈ W) (b : j ∈ W)
    (t : withinLeg (s.get (P i)) (s.get (P j)) (s.get (P k))) : k ∈ W := by
  rcases t with ⟨l,r⟩|⟨l,r⟩
  · exact g i a j b k l r
  exact g j b i a k l r

theorem Packed.early (g : Packed W P .x) (p : Generic P) (a : i ∈ W) (b : j ∈ W)
    (u : Hit P i k) (v : Hit P i j) (t : Sampling.early u.1 ≤ Sampling.early v.1) : k ∈ W := by
  by_cases e : k = j
  · exact e.symm ▸ b
  have r := t.not_gt
  rw [early_lt_early] at r
  apply g.middle a b
  rcases u.1 with ⟨l,d⟩|⟨l,d⟩
  · rw [ite_eq_left (l.trans d)] at r
    exact .inl ⟨l,(le_of_not_gt r).lt_of_ne (p e).1⟩
  rw [ite_eq_right (l.trans d).not_gt] at r
  exact .inr ⟨(le_of_not_gt r).lt_of_ne (p e).1.symm,d⟩

theorem Packed.late (g : Packed W P .y) (p : Generic P) (a : i ∈ W) (b : j ∈ W)
    (u : Hit P k j) (v : Hit P i j) (t : Sampling.late v.2 ≤ Sampling.late u.2) : k ∈ W := by
  by_cases e : k = i
  · exact e.symm ▸ a
  have r := t.not_gt
  rw [late_lt_late] at r
  apply g.middle a b
  rcases u.2 with ⟨l,d⟩|⟨l,d⟩
  · rw [ite_eq_left (l.trans d)] at r
    exact .inl ⟨(le_of_not_gt r).lt_of_ne (p e).2.1.symm,d⟩
  rw [ite_eq_right (l.trans d).not_gt] at r
  exact .inr ⟨l,(le_of_not_gt r).lt_of_ne (p e).2.1⟩

theorem Packed.horizontal (g : Packed W P .x) (p : Generic P) (v : BothIn W y)
    (b : x.2 = false) (e : atIndex x = atIndex y) (m : offset x ≤ offset y) : BothIn W x := by
  rcases x with ⟨⟨⟨k,l⟩,u⟩,_|_⟩
  · rcases y with ⟨⟨⟨i,j⟩,w⟩,_|_⟩
    · change k = i at e
      subst i
      exact ⟨v.1,g.early p v.1 v.2 u.2.2 w.2.2 m⟩
    change (Sampling.early _:ℝ) ≤ (Sampling.late _:ℝ) - 1 at m
    linarith [(early_spec u.2.2.1).1,(late_spec w.2.2.2).2.1]
  contradiction

theorem Packed.vertical (g : Packed W P .y) (p : Generic P) (v : BothIn W y)
    (b : x.2 = true) (e : atIndex x = atIndex y) (m : offset y ≤ offset x) : BothIn W x := by
  rcases x with ⟨⟨⟨k,l⟩,u⟩,_|_⟩
  · contradiction
  rcases y with ⟨⟨⟨i,j⟩,w⟩,_|_⟩
  · change (Sampling.early _:ℝ) ≤ (Sampling.late _:ℝ) - 1 at m
    linarith [(early_spec w.2.2.1).1,(late_spec u.2.2.2).2.1]
  change l = j at e
  subst j
  change (Sampling.late _:ℝ)-1 ≤ (Sampling.late _:ℝ)-1 at m
  exact ⟨g.late p v.1 v.2 u.2.2 w.2.2 (by rw [sub_le_sub_iff_right] at m;exact m),v.2⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
