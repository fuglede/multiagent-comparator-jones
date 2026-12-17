import ArborescentTopology.GridComparison

/-!
# Crossings supported inside an interval of a sampled component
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

/-- Both legs of the intersection have both their endpoints in W. -/
def InnerSite (W : Set (Index N)) (a : Cell N) :=
  a.1 ∈ W ∧ succ a.1 ∈ W ∧ pred a.2 ∈ W ∧ a.2 ∈ W

def InternalList (W : Set (Index N)) (L : List (Cell N)) := ∀ a ∈ L, InnerSite W a

def ChangesIn (P : Index N → Space) (W : Set (Index N)) (c : Cell N → Bool) :=
  ∀ k l, Hit P k l → ¬InnerSite W (k,l) → c (k,l) = signs P (k,l)

def replaceSites (W : Set (Index N)) (c f : Cell N → Bool) : Cell N → Bool :=
  fun a => if InnerSite W a then c a else f a

theorem InnerSite.mono (h : InnerSite W a) (w : W ⊆ V) : InnerSite V a :=
  ⟨w h.1,w h.2.1,w h.2.2.1,w h.2.2.2⟩

theorem InternalList.mono (h : InternalList W L) (w : W ⊆ V) : InternalList V L :=
  fun _ t => (h _ t).mono w

theorem ChangesIn.mono (h : ChangesIn P W c) (w : W ⊆ V) : ChangesIn P V c :=
  fun _ _ t r => h _ _ t fun g => r (g.mono w)

theorem ChangesIn.replace (h : ChangesIn P V f) (w : W ⊆ V) (c) :
    ChangesIn P V (replaceSites W c f) := by
  intro k l t r
  rw [replaceSites,ite_eq_right (show ¬InnerSite W (k,l) from fun g => r (g.mono w)),h _ _ t r]

theorem ChangesIn.mixes (h : ChangesIn P W c) (q : ChangesIn P W f)
    {g} (t : Mixes c f g) : ChangesIn P W g :=
  fun k l u r => (t (k,l)).elim (fun e => e.trans (h k l u r)) (fun e => e.trans (q k l u r))

theorem resolve_replace (h : InternalList W L) (c f : Cell N → Bool)
    {r : List Bool} (t : r.length = L.length) :
    resolve (replaceSites W c f) L r = replaceSites W (resolve c L r) f := by
  funext a
  by_cases u : a ∈ L
  · rw [resolve_at _ c L t u,replaceSites,ite_eq_left (h a u)]
  simp only [resolve_off _ _ _ u,replaceSites]

variable [NeZero N]

def SafeChanges (n : ℕ) (v : 1 < N) (p : Generic P) (V : Set (Index N)) (L : List (Cell N)) :=
  ∀ c f, ChangesIn P V c → ChangesIn P V f → Compare n L.length (cube v p c L) (cube v p f L)

theorem safe_top (v : 1 < N) (p : Generic P) (V : Set (Index N)) (a : n ≤ L.length+1) :
    SafeChanges n v p V L := fun c f _ _ => cube_top v p c f a

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
