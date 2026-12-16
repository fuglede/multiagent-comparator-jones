import ArborescentTopology.LocalModel

/-!
# A product neighborhood of the marked torus and charts in the open solid torus
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

abbrev Band := I × Torus

variable {X : Type} [TopologicalSpace X]

structure Collar (i : Torus → X) where
  put : Band → X
  embed : IsEmbedding put
  wall : ∀ t, put (1,t) = i t
  near : ∀ t, Set.range put ∈ 𝓝 (i t)

structure Bordered (i : Torus → X) : Prop where
  collar : Nonempty (Collar i)
  inside : ∀ x, x ∉ Set.range i → Euclidean x

theorem wall_iff (x : Solid) : x ∈ Set.range wall ↔ SumBall.norm x.1.val = 1 :=
  (wall_range x).symm.trans (solid_boundary x)

theorem inside_solid (x : Solid) (h : x ∉ Set.range wall) : Euclidean x := by
  have e := lt_of_le_of_ne (norm_bounds x.1).2 (fun t => h ((wall_iff _).mpr t))
  have a : Set.range (Subtype.val : Diamond → Plane) ∈ 𝓝 x.1.val := by
    filter_upwards [norm_continuous.continuousAt.eventually (gt_mem_nhds e)] with z t
    exact ⟨⟨z,by change SumBall.norm z < 1 at t;unfold SumBall.norm at t;linarith⟩,rfl⟩
  obtain ⟨f,t,_⟩ := local_chart IsEmbedding.subtypeVal x.1 a
  exact Around.prod (show Around Plane x.1 from ⟨f,t⟩) (angle_chart x.2)

def bandPoint (v : Band) : Solid :=
  (contract (SumBall.scale true v.1) (rim v.2.1),v.2.2)

theorem band_norm (v : Band) :
    SumBall.norm (bandPoint v).1.val = (1+(v.1:ℝ))/2 := by
  have h : SumBall.norm (rim v.2.1).val = 1 := (rim_boundary _).mpr ⟨_,rfl⟩
  simp [bandPoint,norm_contract,h,SumBall.scale,bit]

theorem band_embedding : IsEmbedding bandPoint := by
  have c : Continuous bandPoint :=
    (contract_continuous.comp (((scale_continuous true).comp continuous_fst).prodMk
      (rim_continuous.comp continuous_snd.fst))).prodMk continuous_snd.snd
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  rintro ⟨s,a,b⟩ ⟨t,u,v⟩ e
  have j := congrArg (fun w : Solid => SumBall.norm w.1.val) e
  simp only [band_norm] at j
  have k : s = t := Subtype.ext (by linarith)
  subst t
  have q : (SumBall.scale true s : ℝ) ≠ 0 := by simp [SumBall.scale,bit];linarith [s.prop.1]
  exact Prod.ext rfl (Prod.ext (rim_injective (contract_injective q (congrArg Prod.fst e)))
    (congrArg (fun z : Solid => z.2) e))

theorem band_wall (t) : bandPoint (1,t) = wall t := by
  have a : SumBall.scale true 1 = 1 := Subtype.ext (by norm_num [SumBall.scale,bit])
  simp [bandPoint,a,contract_one,wall,Prod.map]

theorem outer_shell (x : Solid) (t : 1/2 < SumBall.norm x.1.val) : x ∈ Set.range bandPoint := by
  let r := SumBall.norm x.1.val
  have a : 0 < r := by unfold r;linarith
  have b : r ≤ 1 := (norm_bounds _).2
  have e : |x.1.val.1 / r| + 2 * |x.1.val.2 / r| = 2 := by
    rw [abs_div,abs_div,abs_of_pos a,← mul_div_assoc,← add_div,div_eq_iff a.ne']
    unfold r SumBall.norm
    ring
  let d : Diamond := ⟨(x.1.val.1/r,x.1.val.2/r),e.le⟩
  have v : SumBall.norm d.val = 1 := by norm_num [SumBall.norm,d,e]
  obtain ⟨w,j⟩ := (rim_boundary _).mp v
  have u : 1/2 < r := t
  let s : I := ⟨2*r-1,by constructor <;> linarith⟩
  have k : (SumBall.scale true s : ℝ) = r := by simp [SumBall.scale,s,bit]
  refine ⟨(s,w,x.2),Prod.ext (Subtype.ext ?_) rfl⟩
  simp [bandPoint,j,contract,k,d,mul_div_cancel₀ _ a.ne']

def modelCollar : Collar wall where
  put := bandPoint
  embed := band_embedding
  wall := band_wall
  near t := by
    have e : 1/2 < SumBall.norm (wall t).1.val := by
      rw [(wall_iff _).mp ⟨t,rfl⟩];norm_num
    have c : Continuous (fun x : Solid => SumBall.norm x.1.val) :=
      norm_continuous.comp (continuous_subtype_val.comp continuous_fst)
    exact (c.continuousAt.eventually (lt_mem_nhds e)).mono fun x a => outer_shell x a

theorem solid_bordered : Bordered standard.port := ⟨⟨modelCollar⟩,inside_solid⟩

end Jones.Arborescent.Pillow.Geometry.Charts
