import ArborescentTopology.GridContraction

/-!
# Planar transport now follows from the local crossing switch alone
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

variable [NeZero N] {v : 1 < N} {F : I → Source → Space}

theorem Columns.compatible (h : Columns P Q i j) (v : 1 < N)
    {o : Cell N → Bool} {z : Bool} (g : Heights i j o z) :
    Together (data v h.left (signed P o)) (data v h.right (signed Q o)) :=
  h.together (grid_contracts v) g

theorem SwitchRule.steps (a : SwitchRule v n) (t : Steps n P Q) :
    Connects n (diagram v t.generic.1) (diagram v t.generic.2) :=
  t.networks a (plane_rule a)

theorem Embedded.transport (h : Embedded F) (n)
    (a : ∀ (N : ℕ) [NeZero N] (v : 1 < N), SwitchRule v n)
    {D E : PairData} (p : Reads (F 0) D) (q : Reads (F 1) E) : Connects n D E :=
  h.connects n a (fun _ _ v => plane_rule (a _ v)) p q

theorem Embedded.first (h : Embedded F)
    {D E : PairData} (p : Reads (F 0) D) (q : Reads (F 1) E) : Connects 1 D E :=
  h.transport 1 (fun _ _ v => switch_first v) p q

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
