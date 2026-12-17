import ArborescentTopology.JoinedArrows

/-!
# Computing the writhe of the traversal from the two oriented diagrams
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

theorem mating {f g : Flow} (t : Arrows u (showAt false) V f) (w : Arrows u rear W g)
    (p : Relative d.realize V) (q : Relative e.realize W) : g = f.mate := by
  have h (x y) : g.arrow (x,y) = f.mate.arrow (x,y) := by
    have j : showAt false (corner (!x,y)) = rear (corner (x,y)) := by
      change showAt false _ = showAt true (SumBall.mirror _)
      rw [(reflection_arrow f x y).1,showAt,showAt,corner,frame_fixed]
      exact congrArg Three.round (hem_eq.mpr ⟨rfl,.inr ⟨_,rfl⟩⟩)
    rw [(reflection_arrow f x y).2]
    exact t.incompatible w opposite p q _ _ j
  exact Prod.ext (Prod.ext (h false false) (h false true))
    (Prod.ext (h true false) (h true true))

namespace Reading

variable {n : ℕ} {D : Crossings K n} {U : Strands α K}

theorem weight_pair (R : Reading U D u) (f g : α → Bool) :
    Bracket.power (R.convert f) (R.convert g) = ∑ i, weight (f i) (g i) := by
  rw [Bracket.power,← Equiv.sum_comp R.number]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [R.converted,R.converted]
  cases f i <;> cases g i <;> cases R.direction i <;> rfl

theorem weight_ones (R : Reading U D u) (f : α → Bool) :
    Bracket.writhe (R.convert f) = ∑ i, weight (f i) (along R.way i) := by
  have j : (fun _ => true) = R.convert (along R.way) := by
    funext x
    obtain ⟨i,rfl⟩ := R.number.surjective x
    rw [R.converted]
    exact (beq_self_eq_true _).symm
  rw [Bracket.writhe,j,R.weight_pair]

end Reading

namespace Drawing

variable {B : Drawing d α} {C : Drawing e β}

def weights (B : Drawing d α) (C : Drawing e β) : α ⊕ β → Bool := Sum.elim B.shade C.shade

variable {D : Crossings (B.closed C) (d.count + e.count)} {z : Angle ≃ₜ B.closed C}

theorem arrows (h : B.FollowsArrows) (p : C.FollowsArrows)
    (R : Reading (B.strands C) D z) :
    Writhe d e (Bracket.writhe (R.convert (B.weights C))) := by
  obtain ⟨f,t,l⟩ := h z (showAt false) (R.way ∘ Sum.inl) (front_embedding _) subset_union_left
    (fun i r => ⟨_,R.direct (.inl i) r,fun _ => rfl⟩)
  obtain ⟨g,w,m⟩ := p z rear (R.way ∘ Sum.inr) rear_embedding subset_union_right
    (fun i r => ⟨_,R.direct (.inr i) r,fun _ => rfl⟩)
  have k := mating t w B.relative C.relative
  subst g
  rw [R.weight_ones,Fintype.sum_sum_type]
  exact ⟨_,_,_,l,m,rfl⟩

theorem read_power (R : Reading (B.strands C) D z) (s : d.State) (t : e.State) :
    Bracket.power (R.convert (B.weights C)) (R.convert (B.combine C (s,t))) =
      d.power s + e.power t := by
  rw [R.weight_pair]
  exact (B.combined_power C s t).symm

end Drawing

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
