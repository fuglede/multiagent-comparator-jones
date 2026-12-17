import ArborescentTopology.WindowHeights

/-!
# Uniform exchange of two columns for all resolutions of interior crossings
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

theorem Along.pass_eq (h : Along P Q i .x) (p : Generic P) (q : Generic Q)
    (b : j ∉ W) (w : Passed P Q i .x = {j}) (c) :
    passChoice P W i j c = passChoice Q W i j c := by
  have o {k l} (t : k ∈ W) (u : l ∈ W) :
      (P k).1.1 < (P l).1.1 ↔ (Q k).1.1 < (Q l).1.1 := by
    apply h.order_same p q
    · rw [w,mem_singleton_iff]
      exact fun e => b (e ▸ t)
    rw [w,mem_singleton_iff]
    exact fun e => b (e ▸ u)
  have f : ∀ a, (P a).1.2 = (Q a).1.2 := h.order_other (r:=.y) (by decide)
  have g : ∀ a, (P a).2 = (Q a).2 := h.order_other (r:=.z) (by decide)
  funext a
  by_cases r : InnerSite W a
  · simp only [passChoice,ite_eq_left r,forward,dx,dy,mul_pos_iff,sub_pos,sub_neg,
      o r.1 r.2.1,o r.2.1 r.1,f]
  simp only [passChoice,ite_eq_right r,choices_eq h,g]

variable [NeZero N] {v : 1 < N} {p : Generic P} {q : Generic Q}

/-- A single choice of signs outside W works for all assignments inside W.
The auxiliary signs differ from the actual heights only within V. -/
def Exchange (v : 1 < N) (p : Generic P) (q : Generic Q) (W V : Set (Index N)) :=
  ∃ f g, ChangesIn P V f ∧ ChangesIn Q V g ∧
    ∀ c, LocalChange (data v p (replaceSites W c f)) (data v q (replaceSites W c g))

theorem Along.exchangeX {B D} (h : Along P Q i .x) (v : 1 < N)
    (p : Generic P) (q : Generic Q) (u : i ∈ W) (b : j ∉ W) (w : Passed P Q i .x = {j})
    (r : BoundsBox P W V B) (t : BoundsBox Q W V D) : Exchange v p q W V := by
  refine ⟨_,_,r.raised p u j,t.raised q u j,fun c => ?_⟩
  rw [raised_replace,raised_replace,h.pass_eq p q b w]
  rcases h.columns p q w with a|a
  · exact .basic (.inl (a.compatible v (pass_heights q u b _)))
  exact .symm (.basic (.inl (a.symm.compatible v (pass_heights q u b _))))

theorem Exchange.compare (e : Exchange v p q W V) (w : W ⊆ V) (l : InternalList W L)
    (r : SafeChanges n v p V L) (t : SafeChanges n v q V L)
    (a : ChangesIn P V c) (b : ChangesIn Q V f) :
    Compare n L.length (cube v p c L) (cube v q f L) := by
  obtain ⟨d,g,h,j,z⟩ := e
  apply Compare.trans (r _ _ a (h.replace w c))
  refine Compare.trans ?_ (t _ _ (j.replace w c) b)
  apply Compare.localChange
  intro s k
  rw [cube,cube,resolve_replace l _ _ k,resolve_replace l _ _ k]
  exact z _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
