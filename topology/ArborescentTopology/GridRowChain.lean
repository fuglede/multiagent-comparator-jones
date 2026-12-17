import ArborescentTopology.GridEnumeration

/-!
# Assembling the sorted rows of two neighboring columns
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

def lane (P Q : Index N → Space) (S : Set Bool) (i j : Index N) (o : Cell N → Bool)
    (left right : Index N → ι) (m : Index N → Fin 6 → ι) (k : Index N) : Lane ι :=
  ⟨left k,right k,m k,atTile P S o k i,atTile P S o k j,atTile Q S o k j,atTile Q S o k i⟩

variable {R : List (Index N)} (left right : Index N → ι) (m : Index N → Fin 6 → ι)

theorem Columns.chainFrom (h : Columns P Q i j) (v : 1 < N) (g : Heights i j o z) (S)
    (a : R.Pairwise fun x y => (P x).1.2 < (P y).1.2) {f : Index N → Bool}
    (t : TailCut f R) (u : ∀ x y, (P x).1.2 < (P y).1.2 → f y → f x) :
    Strip.Chain (lane P Q S i j o left right m) (bridge P S i j z f) R .straight := by
  induction R generalizing f with
  | nil =>
    have w : f = fun _ => true := by
      funext k
      exact Bool.eq_true_of_not_eq_false fun e => List.not_mem_nil ((t k).mp e)
    rw [w,bridge_constant]
    exact .nil _
  | cons k R ih =>
    obtain ⟨rfl,e⟩ := head_cuts h.left a t u
    refine .cons (h.row v g S k) (ih (List.pairwise_cons.mp a).2 e ?_)
    intro x y w c
    exact decide_eq_true (w.le.trans (of_decide_eq_true c))

theorem Columns.chain (h : Columns P Q i j) (v : 1 < N) (g : Heights i j o z)
    (S) (a : Sorted P .y R) :
    Strip.Chain (lane P Q S i j o left right m) .straight R .straight := by
  have t : TailCut (fun _ => false) R := fun k => iff_of_true rfl (a.all k)
  have w := h.chainFrom left right m v g S a.order t (fun _ _ _ l => l)
  rwa [bridge_constant] at w

theorem Columns.sweep [Fintype ι] (h : Columns P Q i j) (v : 1 < N) (g : Heights i j o z)
    (S) (a : Sorted P .y R) {p q : ι × ι} {L}
    (u : Separate (lane P Q S i j o left right m) p q R L) :
    Move (network ι (initial (lane P Q S i j o left right m) .straight p q R ++ L))
      (network ι (finalRows (lane P Q S i j o left right m) .straight p q R ++ L)) :=
  (h.chain left right m v g S a).move u

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
