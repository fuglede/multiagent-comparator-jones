import ArborescentTopology.AdjacentRanks

/-!
# Changing one coordinate of one sample inside the original rectangular box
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

inductive Axis where
  | x | y | z
  deriving DecidableEq

def Axis.get : Axis → Space → ℝ
  | .x,w => w.1.1
  | .y,w => w.1.2
  | .z,w => w.2

def Axis.put : Axis → Space → ℝ → Space
  | .x,w,a => ((a,w.1.2),w.2)
  | .y,w,a => ((w.1.1,a),w.2)
  | .z,w,a => (w.1,a)

theorem Axis.get_put (s : Axis) (w : Space) (x) : s.get (s.put w x) = x := by cases s <;> rfl

theorem Axis.other {s r : Axis} (k : s ≠ r) (w : Space) (x) : s.get (r.put w x) = s.get w := by
  cases s <;> cases r <;> first | rfl | exact False.elim (k rfl)

theorem Axis.ext {w z : Space} (p : ∀ s : Axis, s.get w = s.get z) : w = z :=
  Prod.ext (Prod.ext (p .x) (p .y)) (p .z)

theorem Axis.box_iff {w z u : Space} :
    w ∈ uIcc z u ↔ ∀ s : Axis, s.get w ∈ uIcc (s.get z) (s.get u) := by
  constructor
  · intro h s
    cases s
    · exact ⟨h.1.1.1,h.2.1.1⟩
    · exact ⟨h.1.1.2,h.2.1.2⟩
    exact ⟨h.1.2,h.2.2⟩
  exact fun h => ⟨⟨⟨(h .x).1,(h .y).1⟩,(h .z).1⟩,⟨⟨(h .x).2,(h .y).2⟩,(h .z).2⟩⟩

theorem axis_generic : Generic P ↔ ∀ s : Axis, Function.Injective (s.get ∘ P) := by
  constructor
  · intro h s i j e
    by_contra v
    cases s
    · exact (h v).1 e
    · exact (h v).2.1 e
    exact (h v).2.2 e
  intro h i j v
  exact ⟨(h .x).ne v,(h .y).ne v,(h .z).ne v⟩

theorem covered.interpolate {R C : Index N → Space} {ρ : ℝ}
    (p : covered (fun k => Metric.ball (C k) ρ) P)
    (q : covered (fun k => Metric.ball (C k) ρ) Q)
    (h : ∀ j, R j ∈ uIcc (P j) (Q j)) :
    covered (fun k => Metric.ball (C k) ρ) R :=
  fun i k l m => box_ball (p i k l m) (q i k l m) (h _)

def adjust (P : Index N → Space) (i : Index N) (s : Axis) (x : ℝ) :=
  Function.update P i (s.put (P i) x)

def others (P : Index N → Space) (i : Index N) (s : Axis) :=
  (s.get ∘ P) '' {j | j ≠ i}

def Along (P Q : Index N → Space) (i : Index N) (s : Axis) :=
  (∀ j, j ≠ i → P j = Q j) ∧ (∀ r : Axis, r ≠ s → r.get (P i) = r.get (Q i))

variable {r s : Axis} {x : ℝ}

theorem adjust_at (P : Index N → Space) (i s x) :
    Axis.get s (adjust P i s x i) = x := by rw [adjust,Function.update_self,Axis.get_put]

theorem adjust_rest (h : j ≠ i) (P : Index N → Space) (s x) : adjust P i s x j = P j :=
  Function.update_of_ne h _ _

theorem adjust_pair (P : Index N → Space) (i s x y) :
    Along (adjust P i s x) (adjust P i s y) i s := by
  constructor
  · exact fun j p => (adjust_rest p _ _ _).trans (adjust_rest p _ _ _).symm
  intro r w
  simp only [adjust,Function.update_self,Axis.other w]

theorem along_get (h : Along P Q i s) : adjust P i s (s.get (Q i)) = Q := by
  ext1 j
  by_cases q : j = i
  · subst j
    apply Axis.ext
    intro r
    by_cases v : r = s
    · subst r
      rw [adjust_at]
    rw [adjust,Function.update_self,Axis.other v,h.2 _ v]
  rw [adjust_rest q,h.1 _ q]

theorem adjust_self (P : Index N → Space) (i) (s : Axis) : adjust P i s (s.get (P i)) = P :=
  along_get ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem Generic.avoids (p : Generic P) (i) (s : Axis) : s.get (P i) ∉ others P i s := by
  rintro ⟨j,w,t⟩
  exact w (axis_generic.mp p s t)

theorem Generic.adjust (p : Generic P) (w : x ∉ others P i s) :
    Generic (Sampling.adjust P i s x) := by
  rw [axis_generic]
  intro r j k e
  simp only [Function.comp_apply] at e
  by_cases l : r = s
  · subst r
    by_cases a : j = i <;> by_cases b : k = i
    · exact a.trans b.symm
    · rw [a,adjust_at,adjust_rest b] at e
      exact False.elim (w ⟨_,b,e.symm⟩)
    · rw [b,adjust_at,adjust_rest a] at e
      exact False.elim (w ⟨_,a,e⟩)
    rw [adjust_rest a,adjust_rest b] at e
    exact axis_generic.mp p s e
  have t (j) : r.get (Sampling.adjust P i s x j) = r.get (P j) := by
    by_cases a : j = i
    · rw [a,Sampling.adjust,Function.update_self,Axis.other l]
    rw [adjust_rest a]
  rw [t,t] at e
  exact axis_generic.mp p r e

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
