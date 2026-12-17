import ArborescentTopology.WindowGather

/-!
# Carrying a new unresolved site to a gathered block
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

variable [NeZero N] {v : 1 < N} {p : Generic P} {q : Generic Q}

def Sealed (v : 1 < N) (W : Set (Index N)) :=
  ∀ (P : Index N → Space) (p : Generic P), Gathered W P → ∀ c f,
    (∀ a, ¬InnerSite W a → c a = f a) → LocalChange (data v p c) (data v p f)

theorem split_cube (v : 1 < N) (p : Generic P) (c : Cell N → Bool)
    (u : a ∉ L) :
    Compare n (L.length+1)
      (Model.halves (cube v p (Function.update c a true) L)
        (cube v p (Function.update c a false) L)) (cube v p c (a::L)) := by
  apply Compare.localChange
  rintro (_|⟨b,t⟩) g
  · simp at g
  have e : t.length = L.length := by simpa using g
  cases b <;> simp only [Model.halves,cube,resolve_update _ _ e u] <;> exact .refl _

theorem carry_cube (u : a ∉ L)
    (h : Compare n (a::L).length (cube v p c (a::L)) (cube v q f (a::L)))
    (e : Compare n L.length (cube v q (Function.update f a true) L)
      (cube v q (Function.update f a false) L)) :
    Compare n L.length (cube v p (Function.update c a true) L)
      (cube v p (Function.update c a false) L) :=
  .carry (.trans (split_cube v p _ u) (.trans h (.symm (split_cube v q _ u)))) e

theorem Sealed.switch (h : Sealed v W) (p : Generic P) (g : Gathered W P)
    (c : Cell N → Bool) (l : InternalList W L) (u : InnerSite W a) :
    Compare n L.length (cube v p (Function.update c a true) L)
      (cube v p (Function.update c a false) L) := by
  apply Compare.localChange
  intro t _
  apply h _ p g
  intro y f
  have m : y ∉ L := fun e => f (l _ e)
  have w : y ≠ a := by rintro rfl;exact f u
  rw [resolve_off _ _ _ m,resolve_off _ _ _ m,Function.update_of_ne w,Function.update_of_ne w]

theorem Sealed.reduce (h : Sealed v W) (g : Confined W B A P) (l : InternalList W L)
    (r : ∀ a, InnerSite W a → a ∉ L → BoxControl n v A W V B (a::L)) :
    SafeChanges n v g.1.1 W L := by
  intro c f b d
  apply compare_switches v g.1.1
  intro o t k j w m e
  have u : InnerSite W (k,j) := by
    by_contra x
    exact e ((b _ _ w x).trans (d _ _ w x).symm)
  have l' : InternalList W ((k,j)::L) := by
    intro a y
    rcases List.mem_cons.mp y with rfl|z
    · exact u
    exact l _ z
  obtain ⟨Q,q,y,z⟩ := (r _ u m).gather g l' (b.mixes d t)
  exact carry_cube m z (h.switch q y _ l u)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
