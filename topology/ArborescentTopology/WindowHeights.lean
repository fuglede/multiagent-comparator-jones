import ArborescentTopology.WindowBox

/-!
# Moving a column past an exterior column with arbitrary internal crossing choices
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

open Screen.Bracket.Model.Strip

def passChoice (P : Index N → Space) (W : Set (Index N)) (i j : Index N)
    (c : Cell N → Bool) : Cell N → Bool := fun a =>
  if InnerSite W a then !(forward P a ^^ c a)
  else if a.2 = j ∧ a.1 ∈ W then decide ((P j).2 < (P i).2)
  else choices P i j a

def raised (P : Index N → Space) (W : Set (Index N)) (i j : Index N) :=
  signed P (passChoice P W i j (signs P))

theorem raised_replace (P : Index N → Space) (W : Set (Index N)) (i j c) :
    replaceSites W c (raised P W i j) = signed P (passChoice P W i j c) := by
  funext a
  by_cases w : InnerSite W a
  · rcases a with ⟨k,l⟩
    simp only [replaceSites,raised,signed,passChoice,sense,ite_eq_left w]
    cases forward P (k,l) <;> cases c (k,l) <;> rfl
  simp only [replaceSites,raised,signed,passChoice,ite_eq_right w]

theorem BoundsBox.raised {B} (h : BoundsBox P W V B) (p : Generic P) (u : i ∈ W) (j) :
    ChangesIn P V (Sampling.raised P W i j) := by
  intro k l t a
  have g : ¬InnerSite W (k,l) := fun q => a (q.mono h.subset)
  simp only [Sampling.raised,signed,passChoice,ite_eq_right g,choices]
  by_contra e
  split at e
  · rename_i r
    obtain ⟨rfl,w⟩ := r
    apply a
    apply h.between u w t
    apply change_height
    intro b
    exact e (by rw [t.sense p];unfold sense;rw [b])
  split at e
  · rename_i r
    apply a
    apply h.paired u r t
    apply change_height
    intro b
    exact e (by rw [t.sense p];unfold sense;rw [b])
  exact e (t.sense p).symm

theorem pass_heights (p : Generic P) (u : i ∈ W) (b : j ∉ W) (c) :
    Heights i j (passChoice P W i j c) (decide ((P j).2 < (P i).2)) := by
  have m : i ≠ j := fun e => b (e ▸ u)
  have g := choices_heights p m
  have t (k) : ¬InnerSite W (k,j) := fun r => b r.2.2.2
  constructor
  · intro k a e
    simp [passChoice,t,g.first k a e]
  · intro k a e
    have d : ¬InnerSite W (k,i) := by
      intro r
      rcases e with rfl|rfl
      · exact b r.1
      exact b r.2.1
    simp [passChoice,d,m,g.second k a e]
  intro k a e
  by_cases w : k ∈ W
  · intro x
    rw [x]
    simp [passChoice,t,w]
  have d : ¬InnerSite W (k,i) := fun r => w r.1
  simpa only [passChoice,d,t,w,and_false,ite_false] using g.free k a e

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
