import ArborescentTopology.GaussJoin

/-!
# Closing a circuit cut at a visit recovers its signed Gauss reading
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

variable [Fintype α] {π : Equiv.Perm (α × Bool)} {y : α × Bool}
    {o : ι → κ} {u : α × Bool → κ} {a d : ι}

def reconnect (o : ι → κ) (u : α × Bool → κ) (a : ι) (y x : α × Bool) :=
  if x = y then o a else u x

theorem union_before (o : ι → κ) (u : α × Bool → κ) (a y) :
    unionName o u ∘ beforeCut a y = reconnect o u a y := by
  funext x
  simp only [Function.comp_apply,beforeCut,reconnect]
  split
  · rfl
  exact union_inside ..

theorem OneEdge.contract [Fintype ι] [Fintype κ] (h : OneEdge o u d y) (A : List (Gate ι))
    (p : ∀ {β : Type} (f : ι → β), Tied A f) (w : crossingsOnly A = A) (π a c) :
    Move (Model.insert A (plugs a d (cutList π y c false true)))
      (network κ (gateList (reconnect o u a y ∘ (Equiv.symm π)) u c ++ A.map (Gate.map o))) := by
  have t := (h.labels A p π a c).reduce
  have r : crossingsOnly (cutList π y c a d ++ A.map (Gate.map inl)) =
      gateList (beforeCut a y ∘ (Equiv.symm π)) (insideName ι) c ++ A.map (Gate.map inl) := by
    rw [crossingsOnly,List.filter_append]
    change crossingsOnly (cutList π y c a d) ++ crossingsOnly _ = _
    rw [crossingsOnly_map,w,cutList]
    simp only [crossingsOnly,List.filter_cons,Gate.real,Bool.false_eq_true,ite_false]
    rw [← crossingsOnly,gateList_real]
  have e : unionName o u ∘ insideName ι = u := funext (union_inside _ _)
  rw [r,List.map_append,gateList_map,← Function.comp_assoc,union_before,e,map_comp] at t
  rw [Model.insert,cutList_plugs]
  exact t

variable {z : α × Bool → Source}

theorem close_cut (t : ∀ i, (z i).1 = b) (y : α × Bool) (c : α → Bool) :
    Move (Model.cap (cutList (order z) y c false true)) (gauss {b} z c) := by
  have : IsEmpty (Free {b} z) := no_free t ⟨y.1⟩
  let u := liftEdge {b} z
  let o := fun _ : Unit => u y
  have h : OneEdge o u () y := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,inl_injective,?_,?_⟩
    · intro a j
      simp [o,u,liftEdge,eq_comm]
    rintro (i|i)
    · exact .inr ⟨i,rfl⟩
    exact isEmptyElim i
  have e : reconnect o u () y = u := by
    funext x
    by_cases q : x = y <;> simp [reconnect,q,o]
  let _ : Fintype (Edges {b} z) := edgeFintype {b} z
  have g := h.contract [] (fun _ => Tied.nil _) rfl (order z) () c
  rw [e,List.map_nil,List.append_nil] at g
  rw [gauss_gates]
  exact g

theorem cut_one (t : ∀ i, (z i).1 = b) (p : Function.Injective z) (y : α × Bool) (c : α → Bool) :
    (Model.cap (cutList (order z) y c false true)).value 1 = 2 := by
  rw [(close_cut t y c).value one_ne_zero,gauss_one t p]

end Sampling

end Jones.Arborescent.Pillow.Geometry.Screen
