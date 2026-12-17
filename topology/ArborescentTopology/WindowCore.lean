import ArborescentTopology.GaussLocal

/-!
# A common interior crossing set for the pair and its affected component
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

def OnStrand (W : Set (Index N)) (b : Bool) := ∀ j ∈ W, j.1 = b

abbrev CoreCross (P : Index N → Space) (W : Set (Index N)) :=
  {a : Cell N // a.1 ∈ W ∧ a.2 ∈ W ∧ Hit P a.1 a.2}

def OnStrand.includeAt (h : OnStrand W b) (P : Index N → Space) (u : b ∈ S)
    (a : CoreCross P W) : Cross P S :=
  ⟨a.val,by rw [h _ a.prop.1];exact u,by rw [h _ a.prop.2.1];exact u,a.prop.2.2⟩

theorem OnStrand.injective (h : OnStrand W b) (P : Index N → Space) (u : b ∈ S) :
    Function.Injective (h.includeAt P u) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : Cross P S => x.val) e)

theorem OnStrand.range (h : OnStrand W b) (u : b ∈ S) (x : Cross P S) :
    x ∈ Set.range (h.includeAt P u) ↔ x.val.1 ∈ W ∧ x.val.2 ∈ W := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.prop.1,a.prop.2.1⟩
  rintro ⟨t,r⟩
  exact ⟨⟨x.val,t,r,x.prop.2.2⟩,rfl⟩

theorem OnStrand.away (h : OnStrand W b) (u : b ∈ S)
    (q : ∀ a, ¬InnerSite W a → c a = f a) (x : Cross P S) (a : x ∉ Set.range (h.includeAt P u)) :
    c x.val = f x.val := q _ fun t => a ((h.range u x).mpr ⟨t.1,t.2.2.2⟩)

def OnStrand.core (h : OnStrand W b) (P : Index N → Space) : CoreCross P W × Bool → Source :=
  marks P {b} ∘ strandMap (h.includeAt P (mem_singleton b))

theorem OnStrand.component (h : OnStrand W b) (P : Index N → Space) (x) :
    (h.core P x).1 = b := marks_side {b} _

theorem OnStrand.include_eq (h : OnStrand W b) (P : Index N → Space) (u : b ∈ S) :
    marks P S ∘ strandMap (h.includeAt P u) = h.core P := rfl

variable [NeZero N] {v : 1 < N}

theorem OnStrand.core_inj (h : OnStrand W b) (v : 1 < N) (p : Generic P) :
    Function.Injective (h.core P) :=
  (marks_inj v p _).comp (strandMap_inj (h.injective _ _))

theorem OnStrand.other (h : OnStrand W b) (q : ∀ a, ¬InnerSite W a → c a = f a) (P) :
    reading P {(!b)} c = reading P {(!b)} f := by
  unfold reading
  congr 1
  funext x
  apply q
  intro t
  have a : x.val.1.1 = !b := x.prop.1
  have d := h _ t.1
  simp [d] at a

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
