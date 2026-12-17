import ArborescentTopology.VerticalLabels

/-!
# Product coordinates in the sphere away from the poles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Screen

open Topology Filter unitInterval Branched Charts Three Ball SumBall

attribute [local instance] Branched.two_pos

open Comparison Diagram Holonomy
open Periods (pull Cochain Route)

variable {K : Set RoundThree} {n : ℕ}

namespace Vertical

variable {G : Type} [Group G] {c : Cochain RoundThree G}
variable {P : Projection K n}

open Winding LocalCrossing Patch
variable {x y : K} {F : Frame P x y} {r t d : ℝ} {a b : Bool}

abbrev Cylinder := {u : RoundThree // 0 < raySize u}

def sphereCoordinates : (Boundary × ℝ) ≃ₜ Cylinder where
  toFun p := ⟨atHeight p.1 p.2,positive_at _ _⟩
  invFun u := (double_square.choose.symm ⟨view u.val,view_unit _ u.prop⟩,altitude u.val)
  left_inv p := by
    refine Prod.ext (double_square.choose.injective ?_) (altitude_at _ _)
    change double_square.choose (double_square.choose.symm _) = _
    rw [Homeomorph.apply_symm_apply]
    exact Subtype.ext (view_at _ _)
  right_inv u := by
    refine Subtype.ext (recover u.prop ?_)
    change (double_square.choose (double_square.choose.symm _)).val = _
    rw [Homeomorph.apply_symm_apply]
  continuous_toFun := atHeight_cont.subtype_mk _
  continuous_invFun := by
    have d : Continuous (fun x : Cylinder => raySize x.val) :=
      raySize_cont.comp continuous_subtype_val
    have l (x : Cylinder) : raySize x.val ≠ 0 := x.prop.ne'
    refine Continuous.prodMk (double_square.choose.symm.continuous.comp
      (Continuous.subtype_mk ?_ _)) (Continuous.div (by fun_prop) d l)
    have k := d.inv₀ l
    change Continuous (fun x : Cylinder => times (raySize x.val)⁻¹ (dropHeight x.val.val))
    unfold times dropHeight
    fun_prop

theorem height_embedding :
    IsOpenEmbedding (fun z : Boundary × ℝ => atHeight z.1 z.2) :=
  by
    have d : IsOpenEmbedding (Subtype.val : Cylinder → RoundThree) :=
      (isOpen_lt (continuous_const (y := 0)) raySize_cont).isOpenEmbedding_subtypeVal
    exact d.comp sphereCoordinates.isOpenEmbedding

def boxMap (F : Frame P x y) (z : Space) := atHeight (F.put z.1) z.2

theorem box_nhds {z : Space} (h : map F.put (𝓝 z.1) = 𝓝 (F.put z.1)) :
    map (boxMap F) (𝓝 z) = 𝓝 (boxMap F z) := by
  let L : Space → Boundary × ℝ := fun u => (F.put u.1,u.2)
  have k : map L (𝓝 z) = 𝓝 (L z) := by
    obtain ⟨p,q⟩ := z
    rw [nhds_prod_eq,show L = (fun u : Space => (F.put u.1,id u.2)) from rfl,← prod_map_map_eq,
      map_id,h,nhds_prod_eq]
    rfl
  change map ((fun u : Boundary × ℝ => atHeight u.1 u.2) ∘ L) (𝓝 z) = _
  rw [← map_map,k,height_embedding.map_nhds_eq]
  rfl

theorem box_center (F : Frame P x y) (t : ℝ) :
    boxMap F (0,t) = atHeight (P.project x) t := by rw [boxMap,F.center]

end Vertical

end Jones.Arborescent.Pillow.Geometry.Screen
