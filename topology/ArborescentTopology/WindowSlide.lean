import ArborescentTopology.WindowTrace

/-!
# Moving a line immediately before its next neighbor inside the interval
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

variable {R A : Index N → Space} {B : Set Space} {r : Axis}

def Rectangular (B : Set Space) := ∀ ⦃x y⦄, x ∈ B → y ∈ B → uIcc x y ⊆ B

def NextInside (W : Set (Index N)) (P : Index N → Space) (s : Axis) (i j : Index N) :=
  s.get (P i) < s.get (P j) ∧
  ∀ k ∈ W, s.get (P i) < s.get (P k) → s.get (P j) ≤ s.get (P k)

theorem InBox.adjust (p : InBox W B P) (h : Rectangular B)
    (u : i ∈ W) (w : j ∈ W) {x : ℝ} (a : x ∈ uIcc (s.get (P i)) (s.get (P j)))
    (f : x ∉ others P i s) : InBox W B (Sampling.adjust P i s x) := by
  refine ⟨p.1.adjust f,fun k t => ?_⟩
  by_cases e : k = i
  · subst k
    apply h (p.2 _ u) (p.2 _ w)
    rw [Axis.box_iff]
    intro r
    by_cases v : r = s
    · subst r
      rwa [adjust_at]
    rw [Sampling.adjust,Function.update_self,Axis.other v]
    exact left_mem_uIcc
  rw [adjust_rest e]
  exact p.2 _ t

theorem NextInside.adjust (m : NextInside W P s i j) {x y : ℝ}
    (a : x ∈ uIcc (s.get (P i)) (s.get (P j))) (b : y ∈ uIcc (s.get (P i)) (s.get (P j))) :
    ExteriorPass W (Sampling.adjust P i s x) (Sampling.adjust P i s y) i s := by
  rw [uIcc_of_le m.1.le] at a b
  intro k t u
  have v := t.2
  rw [adjust_at,adjust_at,adjust_rest t.1] at v
  rcases v with ⟨l,r⟩|⟨l,r⟩
  · exact (m.2 k u (a.1.trans_lt l)).not_gt (r.trans_le b.2)
  exact (m.2 k u (b.1.trans_lt l)).not_gt (r.trans_le a.2)

variable [NeZero N]

theorem NextInside.slide (m : NextInside W P s i j) (p : InBox W B P) (h : Rectangular B)
    (u : i ∈ W) (w : j ∈ W) {x : ℝ} (a : x ∈ uIcc (s.get (P i)) (s.get (P j)))
    (f : x ∉ others P i s) : TraceIn W B s P (Sampling.adjust P i s x) := by
  have t := by_ranks (show (others P i s).Finite from (toFinite _).image _)
    (fun x y => TraceIn W B s (Sampling.adjust P i s x) (Sampling.adjust P i s y))
    (fun _ _ _ l r => .append l r) (p.1.avoids _ _) f
  have g : uIcc (s.get (P i)) x ⊆ uIcc (s.get (P i)) (s.get (P j)) :=
    uIcc_subset_uIcc left_mem_uIcc a
  have e := t (fun _ l _ r a b w' => .one (p.adjust h u w (g l) a)
    (p.adjust h u w (g r) b) u (adjust_pair _ _ _ _ _) (m.adjust (g l) (g r))
    (adjust_adjacent p.1 w'))
  rw [adjust_self] at e
  exact e

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
