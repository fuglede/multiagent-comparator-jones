import ArborescentTopology.WindowCore

/-!
# Cancelling a common run of marked crossings in the two readings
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

variable [NeZero N] {v : 1 < N} {p : Generic P} {h : OnStrand W b}

def CoreRun (h : OnStrand W b) (P : Index N → Space) (y : CoreCross P W × Bool) :=
  ∀ (S : Set Bool) (u : b ∈ S), RunIn (h.includeAt P u) (h.core P) (marks P S) y

theorem CoreRun.cancel {y} (a : CoreRun h P y) (v : 1 < N) (p : Generic P)
    (q : ∀ i, ¬InnerSite W i → c i = f i) : LocalChange (data v p c) (data v p f) := by
  have t := a univ (mem_univ _)
  have w := a {b} (mem_singleton _)
  let d := fun x : CoreCross P W => c x.val
  let e := fun x : CoreCross P W => f x.val
  have g := w.one (fun x => c x.val) (h.component P) (h.core_inj v p)
    (fun x => marks_side {b} x) (marks_inj v p _)
  refine local_replace g (cutList_single (order (h.core P)) y d)
    (cutList_single (order (h.core P)) y e) (t.ties _ (fun x => c x.val))
    (w.ties _ (fun x => c x.val)) ?_ ?_ ?_
  · exact t.second (d:=fun x => f x.val) _ (h.away _ q)
  · exact w.second (d:=fun x => f x.val) _ (h.away _ q)
  change Move (reading P {(!b)} c) (reading P {(!b)} f)
  rw [h.other q]
  exact .refl _

theorem OnStrand.empty (_h : OnStrand W b) (v : 1 < N) (p : Generic P)
    (u : IsEmpty (CoreCross P W)) (q : ∀ i, ¬InnerSite W i → c i = f i) :
    LocalChange (data v p c) (data v p f) := by
  have t : data v p c = data v p f := by
    apply data_agrees
    intro k l j
    apply q
    intro a
    exact u.false ⟨(k,l),a.1,a.2.2.2,j⟩
  rw [t]
  exact .refl _

theorem OnStrand.sealed (h : OnStrand W b) (v : 1 < N)
    (r : ∀ (P : Index N → Space), Generic P → Gathered W P → Nonempty (CoreCross P W) →
      ∃ y, CoreRun h P y) : Sealed v W := by
  intro P p g c f q
  rcases isEmpty_or_nonempty (CoreCross P W) with a|a
  · exact h.empty v p a q
  obtain ⟨y,e⟩ := r P p g a
  exact e.cancel v p q

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
