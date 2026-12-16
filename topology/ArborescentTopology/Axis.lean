import ArborescentTopology.ClosedManifold

/-!
# Small equivariant boxes for a half-turn about a straight axis
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

abbrev Block := Diamond × I

def oppositeDisk (d : Diamond) : Diamond :=
  ⟨-d.val,by simpa using d.prop⟩

def flip (z : Block) : Block := (oppositeDisk z.1,z.2)

def pivot : Block := (Periods.central,half)

def halfTurn (z : Space) : Space := (-z.1,z.2)

def centerBox (z : Block) : Space := (z.1.val,z.2.val-1/2)

theorem centerBox_zero : centerBox pivot = 0 := by
  simp [centerBox,pivot,Periods.central,half]

theorem centerBox_embedding : IsEmbedding centerBox := by
  have t : Continuous centerBox := by unfold centerBox;fun_prop
  apply IsClosedEmbedding.isEmbedding
  apply t.isClosedEmbedding
  intro u v e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  exact Prod.ext (Subtype.ext a) (Subtype.ext (sub_left_inj.mp b))

theorem centerBox_near : Set.range centerBox ∈ 𝓝 (0:Space) := by
  have k : SumBall.norm (0 : Space).1 < 1 := by norm_num [SumBall.norm]
  have v : (0:Space).2 ∈ Set.Ioo (-(1/2:ℝ)) (1/2) := by norm_num
  filter_upwards [(norm_continuous.comp continuous_fst).continuousAt.eventually (gt_mem_nhds k),
    continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds v)] with z h t
  change SumBall.norm z.1 < 1 at h
  obtain ⟨a,b⟩ := t
  let d : Diamond := ⟨z.1,by unfold SumBall.norm at h;linarith⟩
  let r : I := ⟨z.2+1/2,by constructor <;> linarith⟩
  exact ⟨(d,r),Prod.ext rfl (add_sub_cancel_right _ _)⟩

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- At every scale the involution is a half-turn on a neighborhood
of the point. The real interval is its entire fixed axis. -/
def Axis (τ : X → X) (x : X) :=
  ∀ U ∈ 𝓝 x, ∃ f : Block → X, IsEmbedding f ∧ f pivot = x ∧ Set.range f ∈ 𝓝 x ∧
    (∀ z, f z ∈ U) ∧ (∀ z, f (flip z) = τ (f z))

theorem axis_zero : Axis halfTurn 0 := by
  intro U h
  have k : Continuous (fun z : ℝ × Block => z.1 • centerBox z.2) :=
    continuous_fst.smul (centerBox_embedding.continuous.comp continuous_snd)
  have e : ({0} : Set ℝ) ×ˢ (Set.univ : Set Block) ⊆
      (fun z : ℝ × Block => z.1 • centerBox z.2) ⁻¹' interior U := by
    rintro ⟨t,z⟩ ⟨rfl,_⟩
    change (0:ℝ) • centerBox z ∈ interior U
    rw [zero_smul]
    exact mem_interior_iff_mem_nhds.mpr h
  obtain ⟨V,W,v,_,a,b,c⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (isOpen_interior.preimage k) e
  obtain ⟨r,d,j⟩ := Metric.mem_nhds_iff.mp (v.mem_nhds (a rfl))
  have g : r/2 ∈ V := j (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (by linarith)];linarith)
  let H : Space ≃ₜ Space := Homeomorph.smulOfNeZero (r/2) (by linarith)
  have m : H 0 = 0 := by change (r/2) • (0:Space) = 0;rw [smul_zero]
  refine ⟨H ∘ centerBox,H.isEmbedding.comp centerBox_embedding,
    by rw [Function.comp_apply,centerBox_zero,m],?_,fun z => interior_subset (c (show (r/2,z) ∈ V ×ˢ W from ⟨g,b trivial⟩)),?_⟩
  · rw [Set.range_comp,← m]
    exact H.isOpenMap.image_mem_nhds centerBox_near
  intro z
  exact Prod.ext (smul_neg (r/2) z.1.val) rfl

variable {τ : X → X} {ρ : Y → Y} {x : X}

theorem Axis.push {f : X → Y} (k : IsEmbedding f) (j : Set.range f ∈ 𝓝 (f x))
    (e : ∀ z, f (τ z) = ρ (f z)) (p : Axis τ x) : Axis ρ (f x) := by
  intro U h
  obtain ⟨g,t,a,b,c,d⟩ := p _ (k.continuous.continuousAt h)
  exact ⟨f ∘ g,k.comp t,congrArg f a,near_comp k j b,c,fun z =>
    (congrArg f (d z)).trans (e _)⟩

theorem Axis.pull {f : X → Y} (k : IsEmbedding f) (j : Set.range f ∈ 𝓝 (f x))
    (e : ∀ z, f (τ z) = ρ (f z)) (p : Axis ρ (f x)) : Axis τ x := by
  intro U h
  obtain ⟨g,t,a,b,c,d⟩ := p _ (near_image k j h)
  choose u l m using c
  have w : f ∘ u = g := funext m
  have i : IsEmbedding (f ∘ u) := by rwa [w]
  refine ⟨u,IsEmbedding.of_comp (k.continuous_iff.mpr i.continuous) k.continuous i,
    k.injective ((m _).trans a),?_,l,fun z => k.injective ?_⟩
  · filter_upwards [k.continuous.continuousAt.eventually (show ∀ᶠ z in 𝓝 (f x),
      z ∈ Set.range g from b)] with y j
    obtain ⟨z,s⟩ := j
    exact ⟨z,k.injective ((m _).trans s)⟩
  rw [m,d,e,m]

theorem Axis.local_map [T2Space Y] {f : X → Y} (k : IsLocalHomeomorph f)
    (e : ∀ z, f (τ z) = ρ (f z)) (p : Axis τ x) : Axis ρ (f x) := by
  intro U h
  obtain ⟨V,v,a,b⟩ := k.isLocallyInjective x
  obtain ⟨g,t,w,j,c,d⟩ := p _ (inter_mem (v.mem_nhds a) (k.continuous.continuousAt h))
  have i : Function.Injective (f ∘ g) := fun y z s =>
    t.injective (b (c y).1 (c z).1 s)
  refine ⟨_,((k.continuous.comp t.continuous).isClosedEmbedding i).isEmbedding,
    congrArg f w,?_,fun z => (c z).2,fun z => (congrArg f (d z)).trans (e _)⟩
  rw [Set.range_comp]
  exact k.isOpenMap.image_mem_nhds j

end Jones.Arborescent.Pillow.Geometry.Charts
