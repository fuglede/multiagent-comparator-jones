import ArborescentTopology.MeshRefineOrder

/-!
# The pair reading is unchanged when vertices are replaced by small ordered blocks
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

open Screen.Bracket Screen.Bracket.Model Sum

variable {α β ι κ : Type} {S : Set Bool} {b : Bool}

variable {M N : ℕ} [NeZero M] [NeZero N] {P : Index M → Space} {Q : Index N → Space}
    {f : Index N → Index M} {i j : Index N} {k l : Index M}

variable {h : Blocks f} {s : Axis}

namespace Refines

theorem swap_sides (t : Refines h P Q) (S : Set Bool) :
    (label (t.names S)) ∘ (sides fun a : Cross P S => forward P a.val) =
      (sides fun a : Cross Q S => forward Q a.val) ∘ (label (t.names S)) := by
  funext a
  change ((t.names S) a.1,a.2 ^^ !(forward P a.1.val)) =
    ((t.names S) a.1,a.2 ^^ !(forward Q (h.tail a.1.val.1,h.head a.1.val.2)))
  rw [t.forward_eq]

theorem marks_order (t : Refines h P Q) (S) :
    SameOrder (marks P S) (marks Q S ∘ label (t.names S)) := by
  have w := (t.visit_order S).pull (sides fun a : Cross P S => forward P a.val)
  rw [Function.comp_assoc,t.swap_sides] at w
  exact w

theorem signs_eq (t : Refines h P Q) (x : Hit P k l) :
    signs P (k,l) = signs Q (h.tail k,h.head l) := by
  have p := t.across_rev .z x.indices.1
  simp only [Axis.get] at p
  simp only [x.sense t.start,(t.raise x).sense t.finish,t.forward_eq,p]

theorem move (t : Refines h P Q) (S) :
    Move (reading P S (signs P)) (reading Q S (signs Q)) :=
  gauss_move S (t.marks_order S) (marks_inj h.coarse t.start S) (marks_inj h.fine t.finish S)
    (c:=fun a : Cross P S => signs P a.val) (r:=fun a : Cross Q S => signs Q a.val)
    (fun a => t.signs_eq a.prop.2.2)

theorem together (t : Refines h P Q) :
    Together (diagram h.coarse t.start) (diagram h.fine t.finish) :=
  ⟨t.move _,fun _ => t.move _⟩

end Refines

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
