import ArborescentTopology.WindowPacking

/-!
# Packing both axes and transporting the entire cube of interior resolutions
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

variable [NeZero N] {v : 1 < N}

theorem UpperBlock.gather (h : UpperBlock V W P s) (p : InBox W B P) (r : Rectangular B) :
    ∃ Q, TraceIn W B s P Q ∧ Packed V Q s := by
  have t (n : ℕ) (D : Set (Index N)) (g : UpperBlock D W P s) (m : D.ncard = n) :
      ∃ Q, TraceIn W B s P Q ∧ Packed D Q s := by
    induction n using Nat.strong_induction_on generalizing D with
    | ind n ih =>
      rcases D.eq_empty_or_nonempty with u|u
      · subst D
        exact ⟨P,.start p,fun _ a => (notMem_empty _ a).elim⟩
      obtain ⟨i,a,b⟩ := exists_min_image D (s.get ∘ P) (toFinite _) u
      have l : D \ {i} ⊂ D := ⟨sdiff_subset,fun w => (w a).2 rfl⟩
      obtain ⟨Q,hq,e⟩ := ih _ ((ncard_lt_ncard l).trans_eq m) _ (g.remove b) rfl
      have f (k) (c : k ∈ D) : s.get (Q i) ≤ s.get (Q k) := by
        rw [← not_lt,← hq.order (g.1 c) (g.1 a)]
        exact not_lt.mpr (b k c)
      obtain ⟨R,y,w⟩ := (g.transport hq).extend hq.ends.2.1 r a f e
      exact ⟨R,hq.append y,w⟩
  exact t _ _ h rfl

theorem InBox.gather (p : InBox W B P) (r : Rectangular B) (s) :
    ∃ Q, TraceIn W B s P Q ∧ Packed W Q s :=
  UpperBlock.gather (show UpperBlock W W P s from ⟨Subset.rfl,fun _ _ _ a _ => a⟩) p r

def Gathered (W : Set (Index N)) (P : Index N → Space) := Packed W P .x ∧ Packed W P .y

theorem InBox.both (p : InBox W B P) (r : Rectangular B) :
    ∃ Q R, TraceIn W B .x P Q ∧ TraceIn W B .y Q R ∧ Gathered W R := by
  obtain ⟨Q,t,a⟩ := p.gather r .x
  obtain ⟨R,u,b⟩ := t.ends.2.1.gather r .y
  exact ⟨Q,R,t,u,a.fixed u (by decide),b⟩

theorem BoxControl.gather (h : BoxControl n v A W V B L) (g : Confined W B A P)
    (u : InternalList W L) (t : ChangesIn P W c) :
    ∃ Q, ∃ q : Generic Q, Gathered W Q ∧
      Compare n L.length (cube v g.1.1 c L) (cube v q (signs Q) L) := by
  obtain ⟨e,b⟩ := h _ g
  obtain ⟨R,Q,a,w,j⟩ := g.1.both (fun _ _ a b => e.closed a b)
  exact ⟨Q,w.ends.2.1.1,j,.trans (b _ _ (t.mono e.subset) (fun _ _ _ _ => rfl))
    (.trans (a.compare (by decide) h u g) (w.compare (by decide) h u (g.trans a.ends.2)))⟩

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
