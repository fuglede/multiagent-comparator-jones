import ArborescentTopology.PlaneChart

/-!
# An angular coordinate with a single turn about the origin
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Patch
namespace Winding

def vector (a : Angle) := (Branched.rim a).val

theorem vector_cont : Continuous vector := rim_continuous.subtype_val

theorem vector_inj : Function.Injective vector :=
  Subtype.val_injective.comp rim_injective

theorem vector_unit (a) : SumBall.norm (vector a) = 1 :=
  (rim_boundary (Branched.rim a)).mpr ⟨a,rfl⟩

theorem norm_pos {u : Plane} (h : u ≠ 0) : 0 < SumBall.norm u := by
  refine lt_of_le_of_ne ?_ (Ne.symm (mt norm_zero h))
  unfold SumBall.norm
  positivity

def unitVec (x : Plane) := (x.1 / SumBall.norm x, x.2 / SumBall.norm x)

theorem unitVec_unit {u : Plane} (h : u ≠ 0) : SumBall.norm (unitVec u) = 1 := by
  have b := norm_pos h
  change (|u.1 / SumBall.norm u| + 2 * |u.2 / SumBall.norm u|) / 2 = 1
  rw [abs_div,abs_div,abs_of_pos b,← mul_div_assoc,← add_div,div_right_comm]
  exact div_self b.ne'

def arg (u : Plane) := Function.invFun vector (unitVec u)

theorem arg_eq {u : Plane} (h : u ≠ 0) : vector (arg u) = unitVec u := by
  have t := unitVec_unit h
  let d : Diamond := ⟨unitVec u,by unfold SumBall.norm at t;linarith⟩
  obtain ⟨a,e⟩ := (rim_boundary d).mp t
  have v : vector a = unitVec u := congrArg Subtype.val e
  rw [arg,← v,Function.leftInverse_invFun vector_inj a]

theorem arg_cont {u : Plane} (h : u ≠ 0) : ContinuousAt arg u := by
  apply (vector_cont.isClosedEmbedding vector_inj).isEmbedding.isInducing.continuousAt_iff.mpr
  have b : ContinuousAt unitVec u := by
    have d : Continuous SumBall.norm := by unfold SumBall.norm;fun_prop
    exact (continuousAt_fst.div d.continuousAt (norm_pos h).ne').prodMk_nhds
      (continuousAt_snd.div d.continuousAt (norm_pos h).ne')
  apply b.congr
  filter_upwards [isOpen_compl_singleton.mem_nhds h] with z t
  exact (arg_eq t).symm

def ray (r : ℝ) (a : Angle) : Plane := (r * (vector a).1,r * (vector a).2)

theorem ray_cont : Continuous (fun z : ℝ × Angle => ray z.1 z.2) :=
  (continuous_fst.mul (vector_cont.comp continuous_snd).fst).prodMk
    (continuous_fst.mul (vector_cont.comp continuous_snd).snd)

theorem ray_norm {r : ℝ} (h : 0 < r) (a : Angle) : SumBall.norm (ray r a) = r := by
  have e := vector_unit a
  unfold SumBall.norm at e ⊢
  unfold ray
  simp only [abs_mul,abs_of_pos h]
  linear_combination r * e

theorem ray_ne {r : ℝ} (h : 0 < r) (a : Angle) : ray r a ≠ 0 := by
  intro t
  have b := ray_norm h a
  rw [t] at b
  exact h.ne (by simpa [SumBall.norm] using b)

theorem arg_ray {r : ℝ} (h : 0 < r) (a : Angle) : arg (ray r a) = a := by
  apply vector_inj
  rw [arg_eq (ray_ne h a),unitVec,ray_norm h]
  apply Prod.ext <;> simp only [ray] <;> field_simp

end Winding

end Jones.Arborescent.Pillow.Geometry.Screen
