import ArborescentTopology.SimpleCuts

/-!
# A simply connected standard cover detects exactly the unknotted Conway presentations
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Three Redraw Extremal Holonomy
open Raw (Expr Trace Marks)
open Assembly Jones.Arborescent.Tree

variable {K : Set RoundThree} {x y : Expr} {A B : Set Ball}
open Raw.Laurent

variable (P : Diagram.Presentation K) {ρ : Marks} {z : Jones.Arborescent.Tree.Presentation}
    {p : Picture z}

theorem trivial_reduction (j : Trace ρ P.left.raw P.right.raw p) (u : HasSimpleCover K) :
    z.trivial := by
  obtain ⟨A,a,l⟩ := P.left.placed
  obtain ⟨B,b,r⟩ := P.right.placed
  exact simple_trace j a b u
    (P.realizes.trans ((numerator_relative l r).symm.transport Three.round))

theorem simple_unit (u : HasSimpleCover K) :
    IsCircle K ∧ V.UnitVal (value P.coefficients) := by
  obtain ⟨X,_,_,_,_,_,h,k,t⟩ := u
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact (knot_iff P h k x).mp (Group.Abelianization.surjective_of _).subsingleton

theorem simple_circle (u : HasSimpleCover K) : Raw.Moves.Circle P.left.raw P.right.raw := by
  obtain ⟨a,b⟩ := simple_unit P u
  obtain ⟨_,_,j,_⟩ := Screen.reduction_bound P a.connected b (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  exact Raw.Moves.from_trace j (trivial_reduction P j u)

include P in
theorem simple_iff : HasSimpleCover K ↔ Unknotted K := by
  constructor
  · intro u
    exact P.realizes.trans (Diagram.signed_monomial _ _ (simple_circle P u).monomial)
  intro k
  obtain ⟨_,_,_,h,_,a⟩ := standard_cover P
  obtain ⟨e⟩ := Comparison.sphere_of_unknot h a k
  have := round_simply_connected
  exact ⟨_,_,inferInstance,inferInstance,_,_,h,a,e.toHomotopyEquiv.simplyConnectedSpace⟩

theorem monomial_iff : Raw.Moves.Monomial (closed P.left.raw P.right.raw) ↔ Unknotted K :=
  ⟨fun h => P.realizes.trans (Diagram.signed_monomial _ _ h),
    fun u => (simple_circle P ((simple_iff P).mpr u)).monomial⟩

theorem reduction_iff (j : Trace ρ P.left.raw P.right.raw p) :
    z.trivial ↔ Unknotted K :=
  ⟨fun h => (monomial_iff P).mp (Raw.Moves.from_trace j h).monomial,
    fun u => trivial_reduction P j ((simple_iff P).mpr u)⟩

theorem tensor_zero_iff (j : Trace ρ P.left.raw P.right.raw p) :
    LMO.connected z = 0 ↔ Unknotted K := by
  rw [LMO.connected_eq (p.draw ⟨0,0⟩ ⟨0,0⟩).1.valid,Int.cast_eq_zero,
    (Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.1,reduction_iff P j]

theorem zero_curvature_iff :
    IsConnected K ∧ V.UnitVal (value P.coefficients) ∧ curvature P.coefficients = 0 ↔ Unknotted K := by
  constructor
  · rintro ⟨h,u,t⟩
    exact P.below h u (by omega)
  intro u
  have k := (simple_iff P).mpr u
  obtain ⟨a,b⟩ := simple_unit P k
  obtain ⟨_,p,j,_,_,s,t,_⟩ := Screen.reduction_bound P a.connected b
    (fun _ => ⟨0,0⟩) ⟨0,0⟩ ⟨0,0⟩
  have e := (Assembly.main ⟨0,0⟩ ⟨0,0⟩ p).2.1.mpr (trivial_reduction P j k)
  exact ⟨a.connected,b,by omega⟩

end Jones.Arborescent.Pillow.Geometry.Direct
