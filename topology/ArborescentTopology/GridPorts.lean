import ArborescentTopology.GridGates

/-!
# Directed ends on the board agree with the signed crossing convention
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

open Screen.Bracket.Model.Strip

variable {ι : Type} {k l : Index N} {o : Cell N → Bool} {z : Bool}

variable {A B R : List (Index N)}

def visitPort (x : Cross P S × Bool) (out : Bool) :=
  if x.2 then ver x.1.val.2 x.1.val.1 (revV P x.1.val.2 ^^ out)
  else hor x.1.val.1 x.1.val.2 (revH P x.1.val.1 ^^ out)

def markPort (x : Cross P S × Bool) (out : Bool) :=
  visitPort (sides (fun a : Cross P S => forward P a.val) x) out

theorem Hit.forward_bits (h : Hit P k l) :
    forward P (k,l) = !(revH P k ^^ revV P l) := by
  rcases h.1.bounds.2.2.lt_or_gt with a|a <;> rcases h.2.bounds.2.2.lt_or_gt with b|b <;>
    simp [forward,revH,revV,mul_pos_iff,dx,dy,sub_pos,sub_neg,a,b,a.not_gt,b.not_gt]

def markedSite (x : Cross P S) : Site (Socket N) :=
  ⟨markPort (x,false) false,markPort (x,true) false,markPort (x,false) true,markPort (x,true) true⟩

theorem drawn_site (x : Cross P S) (o) :
    drawnCross P o x.val = gateAt (markedSite x) (signed P o x.val) := by
  have t : forward P x.val = !(revH P x.val.1 ^^ revV P x.val.2) :=
    Hit.forward_bits x.prop.2.2
  simp only [drawnCross,markedSite,markPort,sides,Equiv.coe_fn_mk,visitPort,signed,sense,t]
  cases revH P x.val.1 <;> cases revV P x.val.2 <;> cases o x.val <;> rfl

variable [NeZero N] {r : Socket N → Edges S (marks P S)}

def Directed (P : Index N → Space) (S : Set Bool) (r : Socket N → Edges S (marks P S)) :=
  ∀ x : Cross P S × Bool,
    r (markPort x true) = Sum.inl x ∧ r (markPort x false) = Sum.inl ((order (marks P S)).symm x)

theorem Directed.gate (h : Directed P S r) (x : Cross P S) (o) :
    Gate.map r (drawnCross P o x.val) = gateAt (sites S (marks P S) x) (signed P o x.val) := by
  rw [drawn_site x]
  cases signed P o x.val <;>
    simp only [gateAt,Bool.false_eq_true,ite_true,ite_false,Site.under,Site.over,markedSite,sites,
      Gate.map,(h _).1,(h _).2]

theorem Directed.reduce (d : Directed P S r) (a : Sorted P .x A) (t : Sorted P .y R)
    {l o} (w : WireLabels (board P S o (.refl _) (ver l l (revV P l)) A R) r) :
    Move (gridNet P S o l A R) (reading P S (signed P o)) := by
  refine Move.trans w.reduce ?_
  rw [board_only]
  refine Move.permute (List.Perm.trans (((active_enum a t S).map _).map _) ?_)
  rw [List.map_ofFn,List.map_ofFn]
  apply List.Perm.of_eq
  congr 1
  funext k
  exact d.gate _ _

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
