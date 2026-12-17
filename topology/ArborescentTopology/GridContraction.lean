import ArborescentTopology.GridAllPorts

/-!
# Contraction to the Gauss reading and the unconditional column rule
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

variable {s : Bool} {v : 1 < N} {f t : Index N → Prop}

variable [NeZero N] {w : Edges S (marks P S)}

def referencePort (P : Index N → Space) (S : Set Bool) : Edges S (marks P S) → Socket N
  | .inl x => markPort x true
  | .inr b => legPort P (b.val,0) false (b.val,0) true

theorem socket_reference (v : 1 < N) (p : Generic P) (w : Edges S (marks P S)) :
    Function.LeftInverse (socketName w) (referencePort P S) := by
  rintro (x|b)
  · exact (socket_directed v p w x).1
  let k : Index N := (b.val,0)
  exact (socket_start v p w (k:=k) b.prop.1 false).trans
    (last_free (marks_inj v p S) (mark_ranks P S) b _)

theorem tied_reference (v : 1 < N) (p : Generic P) (a : Sorted P .x A) (t : Sorted P .y R)
    (r : l.1 ∈ S) {g : Socket N → ι}
    (h : Tied (board P S o (.refl _) (anchor P l) A R) g) (x : Socket N) :
    g x = g (referencePort P S (socketName (anchorName P (l:=l) r) x)) := by
  let w := anchorName P (l:=l) r
  let f := g ∘ referencePort P S ∘ socketName w
  have e : Tied (board P S o (.refl _) (anchor P l) A R) f :=
    fun _ _ c => congrArg (g ∘ referencePort P S) (socket_tied v p a t r o _ _ c)
  let m := fun x => g x = f x
  have q (z) : m (referencePort P S z) := by
    simp only [m,f,Function.comp_apply,socket_reference v p w z]
  obtain ⟨u,j,b⟩ := (board_tied v a t).mp (agreement h e)
  have d : Flow P S (anchor P l) A R m := ⟨a,t,u,j,b,fun y => q (.inl y)⟩
  have c := d.starts v p (fun y => q (.inr y))
  exact d.all v p (d.anchor c r) c x

theorem socket_labels (v : 1 < N) (p : Generic P) (a : Sorted P .x A) (t : Sorted P .y R)
    (r : l.1 ∈ S) (o) :
    WireLabels (board P S o (.refl _) (anchor P l) A R) (socketName (anchorName P (l:=l) r)) := by
  refine ⟨socket_onto v p _,socket_tied v p a t r o,?_⟩
  intro ι g h x y e
  exact (tied_reference v p a t r h x).trans ((congrArg (g ∘ referencePort P S) e).trans
    (tied_reference v p a t r h y).symm)

theorem grid_contracts (v : 1 < N) : Contracts v := by
  intro P p S o l r A R a t
  exact (socket_directed v p _).reduce a t (socket_labels v p a t r o)

theorem column_rule (v : 1 < N) : ColumnRule v := (grid_contracts v).columns

theorem plane_rule {n : ℕ} (a : SwitchRule v n) : PlaneRule v n :=
  (column_rule v).plane a

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
