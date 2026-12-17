import ArborescentTopology.PlanDirections

/-!
# The quotient for pairs without a choice of component labels or preferred parametrization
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

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {e : Source ≃ₜ Source} {π : Equiv.Perm Bool} {v : Bool → Bool}

variable {D : Plan α} {E : Plan β} {L : Source → Space}

theorem Plan.either [Fintype α] (D : Plan α) (π : Equiv.Perm Bool) (v) :
    Move (D.change π v).pair.both D.pair.both ∨
    Move (D.change π v).pair.both D.other.pair.both := by
  by_cases a : v false = v true
  · exact .inl (D.change_both π a)
  have w : (v false ^^ π false) = (v true ^^ π true) := by
    have b := π.injective.ne (show false ≠ true by decide)
    revert a b
    cases v false <;> cases v true <;> cases π false <;> cases π true <;> decide
  exact .inr (by rw [← D.change_other π v];exact D.other.change_both π w)

theorem Joined.identity {A B} (h : Joined A B) {x : ℝ} (t : x ≠ 0) :
    A.both.value x * B.denom x = B.both.value x * A.denom x := by
  obtain ⟨_,g,p,q⟩ := h
  exact g.ratio p q t

def EquivalentValue (A B : PairData) :=
  ∀ x : ℝ, x ≠ 0 → A.both.value x * B.denom x = B.both.value x * A.denom x

variable [Fintype α] [Fintype β]

theorem Drawn.oriented (p : Drawn G D) (q : Drawn L E)
    (h : Deforms G (L ∘ relabel π v)) (u : v false = v true) :
    EquivalentValue D.pair E.pair := by
  intro x t
  have g := (h.drawn p (q.change _ _)).identity t
  rwa [E.change_denom π v t,(E.change_both π u).value t] at g

theorem Drawn.unoriented (p : Drawn G D) (q : Drawn L E)
    (t : Ambient (asLink G) (asLink L)) :
    EquivalentValue D.pair E.pair ∨ EquivalentValue D.pair E.other.pair := by
  obtain ⟨π,v,j⟩ := p.ambient q t
  rcases E.either π v with m|m
  · left
    intro x h
    have g := j.identity h
    rwa [E.change_denom π v h,m.value h] at g
  right
  intro x h
  have g := j.identity h
  rw [E.change_denom π v h,m.value h] at g
  rw [Plan.other,E.change_denom (Equiv.refl Bool) id h]
  exact g

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
