import ArborescentTopology.GridCoordinates

/-!
# Replacing a single sample by a sequence of adjacent coordinate moves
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

variable {s : Axis} {x : ℝ} {C : Index N → Space} {ρ : ℝ}

def Passed (P Q : Index N → Space) (i : Index N) (s : Axis) :=
  {j | j ≠ i ∧ withinLeg (s.get (P i)) (s.get (Q i)) (s.get (P j))}

theorem adjust_box (a : x ∈ uIcc (s.get (P i)) (s.get (Q i))) (j) :
    adjust P i s x j ∈ uIcc (P j) (Q j) := by
  by_cases e : j = i
  · subst j
    rw [Axis.box_iff]
    intro r
    by_cases v : r = s
    · subst r
      rwa [adjust_at]
    rw [adjust,Function.update_self,Axis.other v]
    exact left_mem_uIcc
  rw [adjust_rest e]
  exact left_mem_uIcc

theorem others_equal (s : Axis) (h : ∀ j, j ≠ i → P j = Q j) :
    others P i s = others Q i s := image_congr (fun _ k => congrArg _ (h _ k))

theorem adjust_adjacent (p : Generic P) {y : ℝ}
    (a : (betweenRanks (others P i s) x y).Subsingleton) :
    (Passed (adjust P i s x) (adjust P i s y) i s).Subsingleton := by
  have t (j) (m : j ∈ Passed (adjust P i s x) (adjust P i s y) i s) :
      s.get (P j) ∈ betweenRanks (others P i s) x y := by
    refine ⟨⟨_,m.1,rfl⟩,?_⟩
    simpa only [adjust_at,adjust_rest m.1] using m.2
  exact fun _ l _ m => axis_generic.mp p s (a (t _ l) (t _ m))

def Around (C : Index N → Space) (ρ : ℝ) (P : Index N → Space) :=
  Generic P ∧ covered (fun j => Metric.ball (C j) ρ) P

inductive Slides (C : Index N → Space) (ρ : ℝ) (i : Index N) :
    (Index N → Space) → (Index N → Space) → Prop
  | one {P Q : Index N → Space} {s : Axis} : Around C ρ P → Around C ρ Q → Along P Q i s →
      (Passed P Q i s).Subsingleton → Slides C ρ i P Q
  | append {P Q R : Index N → Space} : Slides C ρ i P Q → Slides C ρ i Q R → Slides C ρ i P R

theorem Along.slides [NeZero N] (h : Along P Q i s) (p : Around C ρ P) (q : Around C ρ Q) :
    Slides C ρ i P Q := by
  have g : (others P i s).Finite := (toFinite _).image _
  have f : s.get (Q i) ∉ others P i s := by rw [others_equal s h.1];exact q.1.avoids _ _
  have m (x) (l : x ∈ uIcc (s.get (P i)) (s.get (Q i))) (r : x ∉ others P i s) :
      Around C ρ (adjust P i s x) :=
    ⟨p.1.adjust r,p.2.interpolate q.2 (adjust_box l)⟩
  have a := by_ranks g (fun x y => Slides C ρ i (adjust P i s x) (adjust P i s y))
    (fun _ _ _ l r => .append l r) (p.1.avoids _ _) f
    (fun x l y r a b w => .one (m x l a) (m y r b) (adjust_pair _ _ _ _ _) (adjust_adjacent p.1 w))
  rwa [adjust_self,along_get h] at a

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
