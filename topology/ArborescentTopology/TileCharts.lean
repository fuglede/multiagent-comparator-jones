import ArborescentTopology.AxisReading

/-!
# The local signs of the projected crossing balls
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

def Marked (f : Bool → I → Ball) (w : Bool) :=
  ∃ (F : Plane ≃ₜ Plane) (r : Bool),
    (∀ b t, xy (f b (middle t)) = F (diagonal b t)) ∧
    0 < alt (f r half) ∧ alt (f (!r) half) < 0 ∧ w = !(r ^^ Sense.reverses F)

variable {f : Bool → I → Ball} {w : Bool}

theorem Marked.tile (i : Bool) : Marked (thread i) (!i) := by
  have p (b) : alt (thread i b half) = (Patch.arc i b half).1.2 := by
    rw [thread,switch_slice,alt_wedge]
    rfl
  have m := Patch.linear_crossing i half (by norm_num [half]) (by norm_num [half])
  refine ⟨localPlane,i,middle_xy i,?_,?_,by rw [Sense.chart];simp⟩ <;>
    rw [p] <;> cases i <;> norm_num [m.1,m.2,Disk.side]

theorem Marked.rotate (h : Marked f w) :
    Marked (fun b t => Screen.lift M.turn ⟨0,1⟩ (f b t)) w := by
  obtain ⟨F,r,m,a,c,v⟩ := h
  refine ⟨F.trans Screen.turn,r,fun b t => ?_,?_,?_,?_⟩
  · rw [(turn_view _).1,m];rfl
  · rwa [(turn_view _).2]
  · rwa [(turn_view _).2]
  rw [Sense.product,Sense.quarter,v];simp

theorem Marked.shift (h : Marked f w) (k) :
    Marked (fun b t => Screen.lift M.one k (f b t)) w := by
  obtain ⟨F,r,m,a,c,v⟩ := h
  obtain ⟨x,y,z⟩ := reduce_offset k
  rw [z]
  refine ⟨F.trans (flipPlane x y),r ^^ (x ^^ y),fun b t => ?_,?_,?_,?_⟩
  · rw [(flip_view ..).1,m];rfl
  · rw [(flip_view ..).2]
    cases x <;> cases y <;> simp [reflectAxis,a,c]
  · rw [(flip_view ..).2]
    cases x <;> cases y <;> simp [reflectAxis,a,c]
  rw [v,Sense.product,Sense.flip]
  cases x <;> cases y <;> cases r <;> cases Sense.reverses F <;> rfl

theorem Marked.put (h : Marked f w) (u : ∀ b t, Thin (f b t)) (s) :
    Marked (fun b t => Screen.put s (f b t)) w := by
  obtain ⟨F,r,m,a,c,v⟩ := h
  refine ⟨F.trans (halfMap s),r,fun b t => ?_,?_,?_,?_⟩
  · rw [(put_view _ (u _ _)).1,m];rfl
  · rw [(put_view _ (u _ _)).2]
    exact div_pos a (by norm_num)
  · rw [(put_view _ (u _ _)).2]
    exact div_neg_of_neg_of_pos c (by norm_num)
  rw [v,Sense.product,Sense.half];simp

variable [Fintype α] [Fintype β]

namespace Drawing

def Projected (B : Drawing d α) := ∀ i, Marked (B.paths.run i) (B.shade i)

variable {B : Drawing d α} {C : Drawing e β}

theorem Projected.rotate (h : B.Projected) : B.rotate.Projected := fun i => (h i).rotate

theorem Projected.shift (h : B.Projected) (k) : (B.shift k).Projected := fun i => (h i).shift k

theorem Projected.add (h : B.Projected) (g : C.Projected) : (B.add C).Projected := by
  rintro (i|i)
  · exact (h i).put (fun _ _ => B.regular.thin _ (B.paths.lands ..)) false
  exact (g i).put (fun _ _ => C.regular.thin _ (C.paths.lands ..)) true

end Drawing

theorem marked (d : Diagram) :
    ∃ (α : Type) (_ : Fintype α) (B : Drawing d α), B.FollowsArrows ∧ B.Projected := by
  induction d with
  | horizontal =>
    obtain ⟨B⟩ := no_tiles (d := .horizontal) (.inl rfl)
    exact ⟨_,_,B,B.empty_arrows (.inl rfl),fun i => i.elim⟩
  | vertical =>
    obtain ⟨B⟩ := no_tiles (d := .vertical) (.inr rfl)
    exact ⟨_,_,B,B.empty_arrows (.inr rfl),fun i => i.elim⟩
  | tile i => exact ⟨_,_,_,Drawing.single_arrows i,fun _ => Marked.tile i⟩
  | turn d ih =>
    obtain ⟨A,u,B,h,p⟩ := ih
    exact ⟨A,u,_,h.rotate,p.rotate⟩
  | translate k d ih =>
    obtain ⟨A,u,B,h,p⟩ := ih
    exact ⟨A,u,_,h.shift k,p.shift k⟩
  | sum d e ih jh =>
    obtain ⟨A,u,B,h,p⟩ := ih
    obtain ⟨L,v,C,j,q⟩ := jh
    exact ⟨A ⊕ L,inferInstance,_,h.add j,p.add q⟩

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
