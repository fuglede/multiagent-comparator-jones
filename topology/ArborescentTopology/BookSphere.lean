import ArborescentTopology.PageAngles

/-!
# The product torus on the middle circle of each page
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Weave

open Topology Filter unitInterval Branched Charts Three SumBall Patch

attribute [local instance] Branched.two_pos

open Comparison (radialDisk radialDisk_continuous radialDisk_onto radialDisk_eq)
open Comparison.ProductSphere (Surface first second on_edge pack equal)
open Direct (torus)

theorem sizes (r : I) : max (factor (σ r)).val (factor r).val = (1:ℝ) := by
  simp only [factor,coe_symm_eq,min_def,max_def]
  grind

theorem size_pair (r u : I) :
    factor (σ r) = factor (σ u) ∧ factor r = factor u ↔ r = u := by
  simp only [Subtype.ext_iff,factor,coe_symm_eq,min_def]
  grind

theorem factor_zero (r : I) : factor r = 0 ↔ r = 0 := by
  simp only [Subtype.ext_iff,factor,show ((0:I):ℝ) = 0 from rfl,min_def]
  grind [r.prop.1]

def inProduct (z : PageCoord) : Surface :=
  pack (radialDisk (factor (σ z.2.1),around z.1)) (radialDisk (factor z.2.1,z.2.2))
    (by rw [radial_norm,radial_norm,sizes])

theorem product_cont : Continuous inProduct := by
  have f : Continuous factor := by unfold factor;fun_prop
  have c : Continuous (fun z : PageCoord =>
      (radialDisk (factor (σ z.2.1),around z.1)).val) :=
    (radialDisk_continuous.comp (((f.comp continuous_symm).comp continuous_snd.fst).prodMk
      (around_cont.comp continuous_fst))).subtype_val
  have d : Continuous (fun z : PageCoord => (radialDisk (factor z.2.1,z.2.2)).val) :=
    (radialDisk_continuous.comp ((f.comp continuous_snd.fst).prodMk continuous_snd.snd)).subtype_val
  exact ((c.prodMk d.fst).prodMk d.snd).subtype_mk _

theorem product_eq (x y : PageCoord) : inBook x = inBook y ↔ inProduct x = inProduct y := by
  obtain ⟨s,r,a⟩ := x
  obtain ⟨t,u,b⟩ := y
  rw [book_eq,equal]
  change _ ↔ radialDisk (factor (σ r),around s) = radialDisk (factor (σ u),around t) ∧
    radialDisk (factor r,a) = radialDisk (factor u,b)
  rw [radialDisk_eq,radialDisk_eq,factor_zero,factor_zero]
  have e : σ u = 0 ↔ u = 1 := by rw [← symm_one];exact symmHomeomorph.injective.eq_iff
  grind [size_pair]

theorem size_onto (s t : I) (h : max (s:ℝ) t = 1) :
    ∃ r : I, factor (σ r) = s ∧ factor r = t := by
  have a := s.prop.1
  have b := t.prop.1
  refine ⟨⟨(1+(t:ℝ)-s)/2,by constructor <;> linarith [s.prop.2,t.prop.2]⟩,?_⟩
  simp only [Subtype.ext_iff,factor,coe_symm_eq,min_def]
  rw [max_def] at h
  grind

theorem product_onto : Function.Surjective inProduct := by
  intro p
  obtain ⟨⟨s,x⟩,a⟩ := radialDisk_onto (first p)
  obtain ⟨⟨t,y⟩,b⟩ := radialDisk_onto (second p)
  obtain ⟨r,h,k⟩ := size_onto s t (by rw [← radial_norm s x,← radial_norm t y,a,b,on_edge])
  obtain ⟨u,rfl⟩ := around_onto x
  refine ⟨(u,r,y),equal.mpr ?_⟩
  change radialDisk (factor (σ r),around u) = first p ∧ radialDisk (factor r,y) = second p
  rw [h,k]
  exact ⟨a,b⟩

theorem product_book :
    ∃ e : Model ≃ₜ RoundThree, ∀ s a, e (page s (radialDisk (half,a))) = torus (around s,a) := by
  obtain ⟨e,j⟩ := common_quotient book_q
    (IsQuotientMap.of_surjective_continuous product_onto product_cont) product_eq
  refine ⟨e.trans Comparison.ProductSphere.toRound,fun s a => ?_⟩
  change Comparison.ProductSphere.toRound (e (inBook (s,half,a))) = _
  rw [j]
  have h : factor (σ half) = 1 := Subtype.ext (by norm_num [factor,half,coe_symm_eq])
  have k : factor half = 1 := Subtype.ext (by norm_num [factor,half])
  apply congrArg Comparison.ProductSphere.toRound
  apply equal.mpr
  change radialDisk (factor (σ half),around s) = rim (around s) ∧
    radialDisk (factor half,a) = rim a
  rw [h,k,radialDisk,radialDisk,contract_one,contract_one]
  exact ⟨rfl,rfl⟩

end Jones.Arborescent.Pillow.Geometry.Weave
