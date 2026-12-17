import ArborescentTopology.TileCharts

/-!
# Reading charts and upper strands on the two hemispheres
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

attribute [local irreducible] Ball.pt wedge slice SumBall.embed

def Visible (f : Bool → I → RoundThree) (w : Bool) :=
  ∃ (F : Plane ≃ₜ Plane) (r : Bool),
    (∀ b t, (view (f b (middle t))).1 = F (diagonal b t)) ∧
    altitude (f (!r) half) < altitude (f r half) ∧
    w = !((r ^^ Sense.reverses F) ^^ decide ((view (f r half)).2 < 0))

theorem altitude_sign (i) {x : Ball} (h : Thin x) :
    (0 < alt x → 0 < altitude (showAt i x)) ∧
    (alt x < 0 → altitude (showAt i x) < 0) := by
  let y := hem i (frame x)
  let d := (euclidean.length y.val)⁻¹
  have a : 0 < d := inv_pos.mpr (euclidean.positive _ (Measure.nonzero y))
  have b : 0 < raySize (showAt i x) := Screen.defined i h
  have k : (showAt i x).val.1.2 = d * (hem i (frame x)).val.1.2 := rfl
  rw [(hem_view ..).2,(frame_core h).2] at k
  rw [altitude,k]
  exact ⟨fun g => div_pos (mul_pos a g) b,
    fun g => div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg a g) b⟩

variable {f : Bool → I → Ball} {w : Bool}

theorem Marked.hemisphere (h : Marked f w) (a : ∀ b t, Thin (f b t)) (s : Bool) :
    Visible (fun b t => showAt s (f b t)) (w ^^ s) := by
  obtain ⟨F,r,m,l,g,v⟩ := h
  have q : 0 < Screen.gap (xy (f r half)) := by
    have j := a r half
    unfold Thin at j
    rw [abs_of_pos l] at j
    linarith
  have z : decide ((view (showAt s (f r half))).2 < 0) = s := by
    rw [showAt_view _ (a _ _)]
    cases s <;> simp [sheet,Disk.side,q,not_lt.mpr q.le]
  refine ⟨F.trans squareMap.symm,r,fun b t => ?_,?_,?_⟩
  · rw [showAt_view _ (a _ _),m];rfl
  · exact lt_trans ((altitude_sign s (a _ _)).2 g) ((altitude_sign s (a _ _)).1 l)
  rw [z,Sense.product,Sense.widen_parity,v]
  cases s <;> cases r <;> cases Sense.reverses F <;> rfl

theorem Marked.mirror (h : Marked f w) :
    Marked (fun b t => coneMap reflect (f b t)) (!w) := by
  obtain ⟨F,r,m,a,c,v⟩ := h
  refine ⟨F.trans (flipPlane true false),r,fun b t => ?_,?_,?_,?_⟩
  · rw [(mirror_view _).1,m];rfl
  · rwa [(mirror_view _).2]
  · rwa [(mirror_view _).2]
  rw [v,Sense.product,Sense.flip]
  cases r <;> cases Sense.reverses F <;> rfl

namespace Drawing

variable [Fintype α] [Fintype β] {B : Drawing d α} {C : Drawing e β}

theorem visible (h : B.Projected) (g : C.Projected) (i) :
    Visible ((B.strands C).run i) (B.weights C i) := by
  cases i with
  | inl i =>
    have t := (h i).hemisphere (fun _ _ => B.regular.thin _ (B.paths.lands ..)) false
    rw [Bool.xor_false] at t
    exact t
  | inr i =>
    have t := (g i).mirror.hemisphere (fun _ _ => C.regular.reflect_input.thin _
      (mem_image_of_mem _ (C.paths.lands ..))) true
    rw [Bool.xor_true,Bool.not_not] at t
    exact t

end Drawing

end Bracket

end Jones.Arborescent.Pillow.Geometry.Screen
