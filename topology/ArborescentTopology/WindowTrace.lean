import ArborescentTopology.WindowExchange

/-!
# Sequences of adjacent exchanges confined to one spatial box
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

def InBox (W : Set (Index N)) (B : Set Space) (P : Index N → Space) :=
  Generic P ∧ ∀ j ∈ W, P j ∈ B

def Confined (W : Set (Index N)) (B : Set Space) (A P : Index N → Space) :=
  InBox W B P ∧ ∀ j ∉ W, P j = A j

theorem Confined.trans (h : Confined W B A P) (t : Confined W B P Q) : Confined W B A Q :=
  ⟨t.1,fun j g => (t.2 j g).trans (h.2 j g)⟩

theorem InBox.refl (h : InBox W B P) : Confined W B P P := ⟨h,fun _ _ => rfl⟩

inductive TraceIn (W : Set (Index N)) (B : Set Space) (s : Axis) :
    (Index N → Space) → (Index N → Space) → Prop
  | start {P : Index N → Space} : InBox W B P → TraceIn W B s P P
  | one {P Q : Index N → Space} {i : Index N} : InBox W B P → InBox W B Q → i ∈ W → Along P Q i s →
      ExteriorPass W P Q i s → (Passed P Q i s).Subsingleton → TraceIn W B s P Q
  | append {P Q R : Index N → Space} : TraceIn W B s P Q → TraceIn W B s Q R → TraceIn W B s P R

theorem TraceIn.ends (h : TraceIn W B s P Q) : InBox W B P ∧ Confined W B P Q := by
  induction h with
  | start p => exact ⟨p,p.refl⟩
  | one p q u v =>
    exact ⟨p,q,fun j t => (v.1 j (fun e => t (e.symm ▸ u))).symm⟩
  | append _ _ u v => exact ⟨u.1,u.2.trans v.2⟩

theorem TraceIn.fixed (h : TraceIn W B s P Q) (t : r ≠ s) (j) :
    r.get (P j) = r.get (Q j) := by
  induction h with
  | start => rfl
  | one _ _ _ a => exact a.order_other t j
  | append _ _ u v => exact u.trans v

theorem TraceIn.order (h : TraceIn W B s P Q) (a : k ∈ W) (b : l ∈ W) :
    s.get (P k) < s.get (P l) ↔ s.get (Q k) < s.get (Q l) := by
  induction h with
  | start => rfl
  | one p q _ t u => exact u.order t p.1 q.1 a b
  | append _ _ u v => exact u.trans v

variable [NeZero N] {v : 1 < N}

def BoxControl (n : ℕ) (v : 1 < N) (A : Index N → Space) (W V : Set (Index N))
    (B : Set Space) (L : List (Cell N)) :=
  ∀ P, ∀ h : Confined W B A P, BoundsBox P W V B ∧ SafeChanges n v h.1.1 V L

theorem TraceIn.compare (h : TraceIn W B s P Q) (z : s ≠ .z)
    (u : BoxControl n v A W V B L) (l : InternalList W L) (g : Confined W B A P) :
    Compare n L.length (cube v h.ends.1.1 (signs P) L) (cube v h.ends.2.1.1 (signs Q) L) := by
  induction h with
  | start => exact .localChange fun _ _ => .refl _
  | one p q w t e m =>
    have r := u _ g
    have d := u _ (g.trans (TraceIn.one p q w t e m).ends.2)
    exact (t.exchange v p.1 q.1 w z m e r.1 d.1).compare r.1.subset l r.2 d.2
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
  | append a _ i j => exact .trans (i g) (j (g.trans a.ends.2))

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
