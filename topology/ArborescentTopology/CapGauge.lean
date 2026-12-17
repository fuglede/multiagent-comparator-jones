import ArborescentTopology.OffReverse

/-!
# Matching transports on the diameter complement using one meridian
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

variable {D : Type} [Group D] {φ : G →* D} {H : Subgroup D} {f : Ball → D}

open scoped Classical

theorem descend_step {f : Lift → D} (h : ∀ z, f (step z 1) = f z) :
    ∃ v : Ball → D, v ∘ wind = f := by
  apply descend_wind
  intro z k
  induction k using Int.induction_on with
  | zero => simp [step]
  | succ i ih => rw [step_add,h,ih]
  | pred i ih => rw [← h (step z _),← step_add,sub_add_cancel,ih]

theorem Wound.push (w : Wound a F g) (φ : G →* D) :
    Wound (pushTo φ a) (φ ∘ F) (φ g) := by
  constructor
  · intro z
    filter_upwards [w.read z] with y t
    change φ (pull a wind z y) * φ (F z) = φ (F y)
    rw [← map_mul,t]
  intro z k
  rw [Function.comp_apply,Function.comp_apply,w.period,map_mul,map_zpow]

theorem Wound.adjust (w : Wound a F g) {d : Cochain Ball G} {q : Lift → G}
    (m : Primitive (pull d wind) q) {u v : G} (t : ∀ z, q (step z 1) = q z * u)
    (j : g * v = v * u) : ∃ f : Ball → G, Match rays (Coloring.adjust f a) d := by
  let k := fun z => q z * (F z * v)⁻¹
  have b (z) : k (step z 1) = k z := by
    unfold k
    rw [w.period,t,zpow_one,mul_assoc (F z),j,← mul_assoc (F z),mul_inv_rev,
      mul_assoc,mul_inv_cancel_left]
  obtain ⟨f,s⟩ := descend_step b
  have e (z) : f (wind z) = q z * (F z * v)⁻¹ := congrFun s z
  refine ⟨f,fun x l => ?_⟩
  obtain ⟨z,rfl⟩ := wind_range.mpr l
  rw [← wind_nhds,eventually_map]
  filter_upwards [w.read z,m z] with y p r
  change a (wind z) (wind y) * F z = F y at p
  change d (wind z) (wind y) * q z = q y at r
  simp only [Coloring.adjust,e,← p,← r,mul_inv_rev,inv_inv,mul_assoc,
    inv_mul_cancel_left,mul_inv_cancel,mul_one]

end Coloring

end Jones.Arborescent.Pillow.Geometry.Screen
