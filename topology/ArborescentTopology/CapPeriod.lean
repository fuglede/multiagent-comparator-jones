import ArborescentTopology.CapWinding

/-!
# The monodromy of a flat transport about the closing arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Holonomy Graph
open Periods (pull Cochain nearby)

namespace Coloring

variable {X Y Z W G : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace W] [Group G]

open Comparison
open Direct (halves polarBlock polar_axis polar_skin)
attribute [local instance] radius_connected
attribute [local irreducible] Ball.pt hem polarBlock


variable {a : Cochain Ball G} {F : Lift → G} {g : G}

structure Wound (a : Cochain Ball G) (F : Lift → G) (g : G) : Prop where
  read : Primitive (pull a wind) F
  period : ∀ z k, F (step z k) = F z * g^k

theorem step_add (z : Lift) (k l : ℤ) : step z (k+l) = step (step z k) l := by
  simp [step]
  ring

theorem period_step (h : Primitive (pull a wind) F) (z : Lift) :
    F (step z 1) = F z * ((F Comparison.start)⁻¹ * F (step Comparison.start 1)) := by
  let f := fun z => step z 1
  have t := h.pullback (step_cont 1)
  change Primitive (pull a (wind ∘ f)) (F ∘ f) at t
  rw [show wind ∘ f = wind from funext fun _ => wind_step ..] at t
  have k := h.compare t Comparison.start z
  dsimp only [Function.comp_apply,f] at k
  rw [k,mul_inv_cancel_left]

theorem wound (h : Away rays a) : ∃ F g, Wound a F g := by
  have b : Flat (pull a wind) := by
    intro z
    obtain ⟨f,t⟩ := h _ (wind_out z)
    exact ⟨f ∘ wind,(wind_cont.continuousAt.eventually t).mono
      (fun _ q => q.pullback wind_cont.continuousAt rfl)⟩
  let f : C(I × Lift,Lift) := ⟨Comparison.expand,expand_continuous⟩
  obtain ⟨F,u⟩ := b.contract f Comparison.start (fun y => by
    change Comparison.expand (0,y) = Comparison.start
    simp [Comparison.expand,Comparison.start,max_eq_left (show y.1.1.val ≤ (1:I) from le_top)])
  have e : (fun y => f (1,y)) = id := by
    funext y
    change Comparison.expand (1,y) = y
    simp [Comparison.expand,min_eq_right (show y.1.2 ≤ (1:I) from le_top)]
  rw [e] at u
  change Primitive (pull a wind) F at u
  let t := (F Comparison.start)⁻¹ * F (step Comparison.start 1)
  have w (z) : F (step z 1) = F z * t := period_step u z
  refine ⟨F,t,u,fun z k => ?_⟩
  induction k using Int.induction_on with
  | zero => simp [step]
  | succ i ih => rw [step_add,w,ih,zpow_add,zpow_one,mul_assoc]
  | pred i ih =>
    apply mul_right_cancel (b := t)
    rw [← w,← step_add,sub_add_cancel,ih,mul_assoc,← zpow_add_one,sub_add_cancel]

theorem descend_wind {D : Type} [Nonempty D] {f : Lift → D}
    (h : ∀ z k, f (step z k) = f z) : ∃ v : Ball → D, v ∘ wind = f := by
  have u : Function.FactorsThrough f wind := by
    intro x y e
    obtain ⟨k,rfl⟩ := wind_eq.mp e
    exact h _ _
  obtain ⟨v,t⟩ := (Function.factorsThrough_iff _).mp u
  exact ⟨v,t.symm⟩

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
