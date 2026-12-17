import ArborescentTopology.ExitChord

/-!
# Connectedness of the angular configuration spaces and uniqueness of real lifts
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Set Patch Winding
open scoped Classical

namespace ExitOrder

open CircuitOrder

variable {x y z : Plane} {a b r s : ℝ} {u v w : Angle}

abbrev Others (u : Angle) := {v : Angle // u ≠ v}

abbrev Pairs := {p : Angle × Angle // p.1 ≠ p.2}

abbrev Gap := Ioo (0:ℝ) 2

theorem distinct (u : Angle) (t : Gap) : u ≠ u + phase t.val := by
  intro h
  have b : phase t.val = 0 := add_eq_left.mp h.symm
  exact t.prop.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨t.prop.1.le,t.prop.2⟩).mp b)

theorem reaches (_h : u ≠ v) : u + phase (CircuitOrder.dist u v) = v := by
  rw [value,add_sub_cancel]

theorem others_connected (u : Angle) : PreconnectedSpace (Others u) := by
  have : PreconnectedSpace Gap := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let f (t : Gap) : Others u := ⟨_,distinct u t⟩
  have c : Continuous f :=
    (continuous_const.add (phase_quotient.continuous.comp continuous_subtype_val)).subtype_mk _
  have g : Function.Surjective f :=
    fun v => ⟨⟨_,CircuitOrder.positive u v.val,short v.prop⟩,Subtype.ext (reaches v.prop)⟩
  rw [preconnectedSpace_iff_univ,← g.range_eq]
  exact isPreconnected_range c

theorem pairs_connected : PreconnectedSpace Pairs := by
  have : PreconnectedSpace Gap := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let f (p : Angle × Gap) : Pairs := ⟨(p.1,p.1 + phase p.2.val),distinct p.1 p.2⟩
  have c : Continuous f :=
    (continuous_fst.prodMk (continuous_fst.add
      (phase_quotient.continuous.comp continuous_snd.subtype_val))).subtype_mk _
  have g : Function.Surjective f := fun v =>
    ⟨(v.val.1,⟨_,CircuitOrder.positive v.val.1 v.val.2,short v.prop⟩),Subtype.ext (Prod.ext rfl (reaches v.prop))⟩
  rw [preconnectedSpace_iff_univ,← g.range_eq]
  exact isPreconnected_range c

theorem real_unique {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (c : Continuous f) (p : ∀ x, phase (f x) = u) (x y : X) : f x = f y := by
  have h : f = fun _ => f y := circle_cover.eq_of_comp_eq c continuous_const
    (funext fun z => (p z).trans (p y).symm) y rfl
  exact congrFun h x

end ExitOrder

end Jones.Arborescent.Pillow.Geometry.Screen
