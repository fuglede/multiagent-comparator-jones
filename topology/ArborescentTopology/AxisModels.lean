import ArborescentTopology.Axis

/-!
# The fixed axes in the open solid torus and in a torus collar
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

theorem local_prod {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] {f : X → Y} {g : Z → W}
    (h : IsLocalHomeomorph f) (k : IsLocalHomeomorph g) : IsLocalHomeomorph (Prod.map f g) := by
  rintro ⟨x,z⟩
  obtain ⟨u,a,rfl⟩ := h x
  obtain ⟨v,b,rfl⟩ := k z
  exact ⟨u.prod v,⟨a,b⟩,rfl⟩

def turn {T : Type} [Neg T] (x : T × ℝ) : T × ℝ := (-x.1,x.2)

theorem product_axis {T : Type} [TopologicalSpace T] [T2Space T] [AddCommGroup T]
    [IsTopologicalAddGroup T] {f : Plane → T} (h : IsLocalHomeomorph f)
    (k : ∀ z, f (-z) = -f z) (m : f 0 = 0)
    (p : T × ℝ) (e : turn p = p) : Axis turn p := by
  let g := Prod.map f (id : ℝ → ℝ)
  let u := (Homeomorph.addRight p) ∘ g
  have b : IsLocalHomeomorph u := (Homeomorph.addRight p).isLocalHomeomorph.comp
    (local_prod h IsOpenEmbedding.id.isLocalHomeomorph)
  have a : u 0 = p := by
    change (f 0, (0:ℝ)) + p = _
    rw [m];exact zero_add p
  have v : -p.1 = p.1 := congrArg Prod.fst e
  have d (z) : u (halfTurn z) = turn (u z) := by
    refine Prod.ext ?_ rfl
    change f (-z.1) + p.1 = -(f z.1 + p.1)
    rw [k,neg_add,v]
  have t := Axis.local_map b d axis_zero
  rwa [a] at t

theorem axis_torus (x : Torus × ℝ) (h : turn x = x) : Axis turn x :=
  product_axis (f := wrap)
    (local_prod circle_cover.isLocalHomeomorph circle_cover.isLocalHomeomorph)
    (fun z => wrap_neg z) rfl x h

def solidCoords (x : Solid) : (ℝ × Angle) × ℝ := ((x.1.val.1,x.2),x.1.val.2)

theorem solidCoords_embedding : IsEmbedding solidCoords := by
  have c : Continuous solidCoords := by unfold solidCoords;fun_prop
  apply IsClosedEmbedding.isEmbedding
  apply c.isClosedEmbedding
  intro x y e
  obtain ⟨u,v⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := Prod.mk.inj u
  exact Prod.ext (Subtype.ext (Prod.ext a v)) b

theorem solidCoords_near {x : Solid} (t : x ∉ Set.range wall) :
    Set.range solidCoords ∈ 𝓝 (solidCoords x) := by
  let f (z : (ℝ × Angle) × ℝ) := SumBall.norm (z.1.1,z.2)
  have k : Continuous f := norm_continuous.comp (continuous_fst.fst.prodMk continuous_snd)
  have a : f (solidCoords x) < 1 :=
    lt_of_le_of_ne (norm_bounds x.1).2 (fun d => t ((wall_iff _).mpr d))
  filter_upwards [k.continuousAt.eventually (gt_mem_nhds a)] with z h
  change SumBall.norm (z.1.1,z.2) < 1 at h
  exact ⟨(⟨(z.1.1,z.2),by unfold SumBall.norm at h;linarith⟩,z.1.2),rfl⟩

theorem axis_solid (x : Solid) (t : x ∉ Set.range wall) (e : swap x = x) :
    Axis swap x := by
  have a : turn (solidCoords x) = solidCoords x := congrArg solidCoords e
  have k := product_axis (f := Prod.map (id : ℝ → ℝ) phase)
    (local_prod IsOpenEmbedding.id.isLocalHomeomorph circle_cover.isLocalHomeomorph)
    (fun _ => rfl) rfl _ a
  exact Axis.pull solidCoords_embedding (solidCoords_near t) (fun _ => rfl) k

def reflectBand (v : Band) : Band := (v.1,-v.2)

theorem band_reflect (v : Band) : bandPoint (reflectBand v) = swap (bandPoint v) := by
  simp only [bandPoint,reflectBand,Prod.fst_neg,Prod.snd_neg,swap,rim_neg,Prod.mk.injEq]
  exact ⟨Subtype.ext (by simp [reverseDisk,contract]),trivial⟩

theorem part_reflect (i : Bool) (x : Solid) : part i (swap x) = swap (part i x) := by
  obtain ⟨b,s,r,a,rfl⟩ := point_onto x
  rw [swap_point,part_point,part_point,swap_point]

end Jones.Arborescent.Pillow.Geometry.Charts
