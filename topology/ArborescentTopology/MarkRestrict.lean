import ArborescentTopology.MarkPlan

/-!
# A match of all signed visits controls both one-component readings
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

variable {G : Source → Space} {m : α → Source} {r s : ℝ} {a d : Source}

variable {N : ℕ} {P : Index N → Space} {i j : Index N}

variable {D : Plan α} {e : α ≃ Cross P univ}

namespace Matches

theorem left (h : Matches D P e) (x) : (D.atMark (x,false)).1 = (e x).val.1.1 :=
  (h.cyclic.1 (x,false)).trans (visit_side (e x,false)).1

theorem right (h : Matches D P e) (x) : (D.atMark (x,true)).1 = (e x).val.2.1 :=
  (h.cyclic.1 (x,true)).trans (visit_side (e x,true)).1

def restrict (h : Matches D P e) (S) : D.Retained S ≃ Cross P S where
  toFun x := ⟨(e x.val).val,by rw [← h.left];exact x.prop.1,
    by rw [← h.right];exact x.prop.2,(e x.val).prop.2.2⟩
  invFun x := ⟨e.symm ⟨x.val,trivial,trivial,x.prop.2.2⟩,by
    rw [h.left,h.right,Equiv.apply_symm_apply]
    exact ⟨x.prop.1,x.prop.2.1⟩⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (congrArg (fun y : Cross P univ => y.val)
    (e.apply_symm_apply ⟨x.val,trivial,trivial,x.prop.2.2⟩))

theorem order (h : Matches D P e) (S) :
    SameOrder (D.paired S) (marks P S ∘ label (h.restrict S)) := by
  let v := sides (fun x : D.Retained S => D.positive x.val)
  have t : SameOrder (D.sub S) (visit ∘ label (h.restrict S)) :=
    h.cyclic.pull (strandMap Subtype.val)
  have r : label (h.restrict S) ∘ v = readNames P S ∘ label (h.restrict S) := by
    funext x
    change (h.restrict S x.1,x.2 ^^ !(D.positive x.1.val)) =
      (h.restrict S x.1,x.2 ^^ !(forward P (e x.1.val).val))
    rw [h.directed]
  have u := t.pull v
  rw [Function.comp_assoc,r] at u
  exact u

variable [Fintype α] [NeZero N]

theorem move (h : Matches D P e) (v : 1 < N) (p : Generic P) (S) :
    Move (D.networkAt S) (reading P S (signs P)) :=
  gauss_move S (h.order S) (D.paired_inj S) (marks_inj v p S)
    (c:=fun x : D.Retained S => D.signAt x.val) (r:=fun x : Cross P S => signs P x.val)
    (fun x => h.signed x.val)

theorem together (h : Matches D P e) (v : 1 < N) (p : Generic P) :
    Together D.pair (diagram v p) :=
  ⟨h.move v p _,fun _ => h.move v p _⟩

end Matches

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
