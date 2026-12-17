import ArborescentTopology.GridPorts

/-!
# Naming the edge at a cut of a cyclically ordered marked curve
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

open Screen.Bracket Screen.Bracket.Model

variable {α β ι : Type} {S : Set Bool} {b : Bool} {g : α → Source} {π τ : Equiv.Perm α}

variable {y : α × Bool → Source} {w : α × Bool → ℝ} {a : α × Bool}
    {f t : α × Bool → Prop} {e d : Edges S y}

def Ranks (y : α × Bool → Source) (w : α × Bool → ℝ) :=
  ∀ a, w a ∈ Ico 0 2 ∧ phase (w a) = (y a).2

def score (w : α × Bool → ℝ) (f : α × Bool → Prop) (a : α × Bool) :=
  if f a then w a + 2 else w a

def LastAt (y : α × Bool → Source) (w : α × Bool → ℝ) (b : Bool)
    (f : α × Bool → Prop) : Edges S y → Prop
  | .inl a => (y a).1 = b ∧ ∀ x, (y x).1 = b → score w f x ≤ score w f a
  | .inr i => i.val = b

theorem LastAt.unique (p : Function.Injective y) (r : Ranks y w)
    (u : LastAt y w b f e) (v : LastAt y w b f d) : e = d := by
  rcases e with x|i <;> rcases d with z|j
  · have g := congrArg phase (le_antisymm (v.2 x u.1) (u.2 z v.1))
    have h (x) : phase (score w f x) = (y x).2 := by
      rw [← (r x).2,score]
      split
      · exact AddCircle.coe_add_period ..
      rfl
    rw [h,h] at g
    exact congrArg Sum.inl (p (Prod.ext (u.1.trans v.1.symm) g))
  · exact (j.prop.2 x (u.1.trans (Eq.symm v))).elim
  · exact (i.prop.2 z (v.1.trans (Eq.symm u))).elim
  exact congrArg Sum.inr (Subtype.ext (Eq.trans u (Eq.symm v)))

theorem LastAt.congr (h : LastAt y w b f e) (m : ∀ a, (y a).1 = b → (f a ↔ t a)) :
    LastAt y w b t e := by
  cases e with
  | inr => exact h
  | inl a =>
    refine ⟨h.1,fun x c => ?_⟩
    simpa only [score,m a h.1,m x c] using h.2 x c

theorem LastAt.wrap (h : LastAt y w b (fun _ => True) e) :
    LastAt y w b (fun _ => False) e := by
  cases e with
  | inr => exact h
  | inl a =>
    refine ⟨h.1,fun x c => ?_⟩
    simpa [score] using h.2 x c

variable [Finite α]

theorem last_exists (y : α × Bool → Source) (w : α × Bool → ℝ) (h : b ∈ S)
    (f : α × Bool → Prop) : ∃ e : Edges S y, LastAt y w b f e := by
  by_cases a : ∀ x, (y x).1 ≠ b
  · exact ⟨.inr ⟨b,h,a⟩,rfl⟩
  push Not at a
  have : Nonempty {x // (y x).1 = b} := ⟨⟨a.choose,a.choose_spec⟩⟩
  obtain ⟨i,u⟩ := Finite.exists_max (fun i : {x // (y x).1 = b} => score w f i.val)
  exact ⟨.inl i.val,i.prop,fun x c => u ⟨x,c⟩⟩

def lastEdge (y : α × Bool → Source) (w : α × Bool → ℝ) (h : b ∈ S)
    (f : α × Bool → Prop) := (last_exists y w h f).choose

theorem last_spec (y : α × Bool → Source) (w : α × Bool → ℝ) (h : b ∈ S)
    (f : α × Bool → Prop) : LastAt y w b f (lastEdge y w h f) :=
  (last_exists y w h f).choose_spec

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
