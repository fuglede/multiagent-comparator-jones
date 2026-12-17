import ArborescentTopology.WindowConsecutive

/-!
# Transport of the two-component quotient through arbitrary continuous embedding paths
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

variable {F : I → Source → Space} {D E : PairData}

theorem switch_rule [NeZero N] (v : 1 < N) (n) : SwitchRule v n :=
  (sealed_windows v).rule n

theorem Steps.transport [NeZero N] (h : Steps n P Q) (v : 1 < N) :
    Connects n (diagram v h.generic.1) (diagram v h.generic.2) :=
  (switch_rule v n).steps h

theorem Embedded.comparison (h : Embedded F) (p : Reads (F 0) D) (q : Reads (F 1) E) (n) :
    Connects n D E := h.transport n (fun _ _ v => switch_rule v n) p q

/-- Cross multiplication also covers nonzero arguments at which
one of the two denominators vanishes. -/
theorem Embedded.ratio (h : Embedded F) (p : Reads (F 0) D) (q : Reads (F 1) E)
    {x : ℝ} (t : x ≠ 0) :
    D.both.value x * E.denom x = E.both.value x * D.denom x :=
  Agree.separate (f:=fun x => D.both.value x * E.denom x)
    (g:=fun x => E.both.value x * D.denom x) (fun n => (h.comparison p q n).ratio) t

def Joined (D E : PairData) :=
  ∃ F : I → Source → Space, Embedded F ∧ Reads (F 0) D ∧ Reads (F 1) E

theorem Joined.comparison (h : Joined D E) (n) : Connects n D E := by
  obtain ⟨_,t,p,q⟩ := h
  exact t.comparison p q n

def PairedCables (A B : Network) :=
  ∃ (C : Cables A) (D : Cables B), Joined C.plus D.plus ∧ Joined C.minus D.minus

theorem PairedCables.linked {A B} (h : PairedCables A B) (n) : Linked n A B := by
  obtain ⟨C,D,t,u⟩ := h
  exact ⟨C,D,t.comparison n,u.comparison n⟩

theorem PairedCables.polynomial {K M : Set RoundThree} {m : ℕ}
    {U : Projection K n} {V : Projection M m} {a : Diagram.IsCircle K} {b : Diagram.IsCircle M}
    (h : PairedCables (U.diagram a) (V.diagram b)) : U.polynomial a = V.polynomial b :=
  linked_polynomial fun j => h.linked (j+1)

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
