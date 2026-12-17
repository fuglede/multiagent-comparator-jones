import ArborescentTopology.WeightedArrows

/-!
# The induced arrows agree across all chart changes and seams
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch CircuitOrder
open scoped Classical

namespace Bracket

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {α β : Type} {A B C S T : Set X} {f g : X → Bool}

open Diagram

variable {i j : Bool} {V W Z : Set Ball} {d e : Diagram}

attribute [local irreducible] Ball.pt wedge slice SumBall.embed Three.round

open LocalCrossing

variable {K L M : Set RoundThree} {u : Angle ≃ₜ K} {x y : RoundThree}
variable {a b : Ball → RoundThree}

variable [Fintype α] [Fintype β]

namespace Drawing

variable {B : Drawing d α} {C : Drawing e β}

theorem FollowsArrows.rotate (h : B.FollowsArrows) : B.rotate.FollowsArrows := by
  intro K u a w j l t
  let m := Screen.lift M.turn ⟨0,1⟩
  have z : IsEmbedding m := lift_embedding (by decide) _
  have g : (a ∘ m) '' B.shape ⊆ K := by rw [image_comp];exact l
  obtain ⟨f,p,q⟩ := h u (a ∘ m) w (j.comp z) g t
  have r : ∃ v, Flow.pullTurn v = f := by
    obtain ⟨⟨a,b⟩,c,d⟩ := f
    exact ⟨((c,a),(d,b)),rfl⟩
  obtain ⟨v,rfl⟩ := r
  refine ⟨v,p.relabel (z := spin) ?_ ?_ (turn_arrow v),.turn q⟩
  · intro y
    unfold corner
    rw [act_pt,spin_mark]
  rintro ⟨x,y⟩
  exact ⟨(!y,x),Prod.ext rfl (Bool.not_not _)⟩

theorem FollowsArrows.shift (h : B.FollowsArrows) (k) : (B.shift k).FollowsArrows := by
  intro K u a w j l t
  let m := Screen.lift M.one k
  have z : IsEmbedding m := lift_embedding (by decide) _
  have g : (a ∘ m) '' B.shape ⊆ K := by rw [image_comp];exact l
  obtain ⟨f,p,q⟩ := h u (a ∘ m) w (j.comp z) g t
  have r : ∃ v, Flow.translate k v = f := by
    refine ⟨Flow.translate k f,?_⟩
    unfold Flow.translate
    cases (k.q%2 == 1) <;> cases (k.p%2 == 1) <;> rfl
  obtain ⟨v,rfl⟩ := r
  refine ⟨v,p.relabel (z := shiftPort (k.q%2 == 1) (k.p%2 == 1)) ?_ ?_ (shift_arrow v k),
    .translate k q⟩
  · intro y
    unfold corner
    rw [act_pt,shift_mark]
  intro y
  refine ⟨shiftPort (k.q%2 == 1) (k.p%2 == 1) y,?_⟩
  cases (k.q%2 == 1) <;> cases (k.p%2 == 1) <;> simp [shiftPort,toggle]

theorem put_outer (i b) : Screen.put i (corner (i,b)) = corner (i,b) := by
  rw [Screen.put,corner,inner_fixed,(ends i b).1,switch_fixed]

theorem put_meet (b) : Screen.put false (corner (true,b)) = Screen.put true (corner (false,b)) := by
  have t := (seam_arrow (false,false) (false,false) (false,false) b).1
  unfold Screen.put corner
  rw [inner_fixed,inner_fixed]
  exact congrArg switch t

theorem FollowsArrows.add (h : B.FollowsArrows) (v : C.FollowsArrows) :
    (B.add C).FollowsArrows := by
  intro K u a w j l t
  let q := a ∘ Screen.put false
  let r := a ∘ Screen.put true
  have m : (q '' B.shape) ∪ (r '' C.shape) = a '' (B.add C).shape := by
    rw [show (B.add C).shape = _ ∪ _ from rfl,Set.image_union]
    simp only [q,r,image_comp]
  rw [← m] at l
  obtain ⟨⟨x,s⟩,p,g⟩ := h u q (w ∘ Sum.inl) (j.comp (put_embedding false))
    (subset_union_left.trans l) (fun i => t (.inl i))
  obtain ⟨⟨z,y⟩,p',g'⟩ := v u r (w ∘ Sum.inr) (j.comp (put_embedding true))
    (subset_union_right.trans l) (fun i => t (.inr i))
  have b (b) := p.incompatible p' (put_faces.after j) B.relative C.relative
    (true,b) (false,b) (congrArg a (put_meet b))
  have d : z = Flow.rev s := Prod.ext (b false) (b true)
  subst z
  refine ⟨(x,y),?_,?_⟩
  · unfold Arrows
    rw [← m]
    rintro ⟨(_|_),b⟩
    · have k := p (false,b)
      change Enters u _ (a (Screen.put false _)) _ at k
      rw [put_outer] at k
      exact k.mono subset_union_left
    have k := p' (true,b)
    change Enters u _ (a (Screen.put true _)) _ at k
    rw [put_outer] at k
    exact k.mono subset_union_right
  rw [Fintype.sum_sum_type]
  exact .sum g g'

end Drawing

theorem weighted (d : Diagram) :
    ∃ (α : Type) (_ : Fintype α) (B : Drawing d α), B.FollowsArrows := by
  induction d with
  | horizontal =>
    obtain ⟨B⟩ := no_tiles (d := .horizontal) (.inl rfl)
    exact ⟨_,_,B,B.empty_arrows (.inl rfl)⟩
  | vertical =>
    obtain ⟨B⟩ := no_tiles (d := .vertical) (.inr rfl)
    exact ⟨_,_,B,B.empty_arrows (.inr rfl)⟩
  | tile i => exact ⟨_,_,_,Drawing.single_arrows i⟩
  | turn d ih =>
    obtain ⟨A,u,B,h⟩ := ih
    exact ⟨A,u,_,h.rotate⟩
  | translate k d ih =>
    obtain ⟨A,u,B,h⟩ := ih
    exact ⟨A,u,_,h.shift k⟩
  | sum d e ih jh =>
    obtain ⟨A,u,B,h⟩ := ih
    obtain ⟨L,v,C,j⟩ := jh
    exact ⟨A ⊕ L,inferInstance,_,h.add j⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
