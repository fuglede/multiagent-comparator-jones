import ArborescentTopology.TangleCover
import Proofs.ConwayPeripheral

/-!
# Meridian disks above the complete inverse image of each rational bridge arc
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open Ball
attribute [local instance] two_pos

theorem line_neg (d k : V) (t : ℝ) : -line d k t = line d k (-t) := by
  rw [line,← wrap_neg,line,wrap_eq]
  exact ⟨k.sign (-1),by simp [period,neg,V.sign];constructor <;> ring⟩

theorem bridge_preimage (d k : V) :
    forget ⁻¹' Set.range (along d k) = Set.range (line d k) := by
  ext x
  constructor
  · rintro ⟨t,h⟩
    rw [← line_project,eq_comm,forget_eq] at h
    rcases h with rfl|rfl
    · exact ⟨t,rfl⟩
    · exact ⟨-t,(line_neg d k t).symm⟩
  rintro ⟨t,rfl⟩
  exact ⟨t,(line_project ..).symm⟩

variable {X : Type} [TopologicalSpace X]

/-- Every lifted parallel through a lattice point bounds a properly
embedded disk. The real parameter records its exact direction in the
marked torus, with an integral shift of origin along the curve. -/
def Meridian (i : Torus → X) (d : V) :=
  ∀ k : V, ∃ (E : Diamond → X) (w : ℤ), IsEmbedding E ∧
    (∀ x, E x ∈ Set.range i ↔ SumBall.norm x.val = 1) ∧
    (∀ t : ℝ, E (rim (phase t)) = i (line d k (t+w))) ∧
    E '' Set.range rim = i '' (forget ⁻¹' Set.range (along d k))

omit [TopologicalSpace X] in
theorem bridge_image {i : Torus → X} {d k : V} {E : Diamond → X} {w : ℤ}
    (h : ∀ t : ℝ, E (rim (phase t)) = i (line d k (t+w))) :
    E '' Set.range rim = i '' (forget ⁻¹' Set.range (along d k)) := by
  rw [bridge_preimage]
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨t,rfl⟩ := phase_quotient.surjective a
    exact ⟨_,⟨_,rfl⟩,(h t).symm⟩
  rintro ⟨_,⟨u,rfl⟩,rfl⟩
  exact ⟨_,⟨phase (u-w),rfl⟩,by rw [h,sub_add_cancel]⟩

theorem inverse_direction (g : M.Marking) (h : g.linearPart.det = 1) :
    (undoMark g).linearPart.act (g.linearPart.act ⟨1,0⟩) = ⟨1,0⟩ := by
  simp only [undoMark,M.inv,M.act,V.mk.injEq]
  unfold M.det at h
  grind

theorem rechart_meridian (g : M.Marking) (h : g.linearPart.det = 1) :
    Meridian (wall ∘ (rechart g h).symm) (g.linearPart.act ⟨1,0⟩) := by
  intro k
  let v := (undoMark g).move k
  let E (d : Diamond) : Solid := (d,phase v.p)
  have f (t : ℝ) : E (rim (phase t)) =
      (wall ∘ (rechart g h).symm) (line (g.linearPart.act ⟨1,0⟩) k (t + ((-v.q:ℤ):ℝ))) := by
    change E _ = wall (lift (undoMark g) _)
    rw [lift_line,inverse_direction g h]
    change _ = wall (line ⟨1,0⟩ v _)
    simp [line,wrap,E,wall]
  refine ⟨E,-v.q,(solid_meridian _).1,?_,f,bridge_image f⟩
  intro d
  rw [Set.range_comp,Set.range_eq_univ.mpr (rechart g h).symm.surjective,
    Set.image_univ,← wall_range,solid_boundary]

theorem slope_cover (g : M.Marking) (h : g.linearPart.det = 1) :
    ∃ C : TangleCover Solid (slope (g.linearPart.act ⟨1,0⟩)),
      Meridian C.port (g.linearPart.act ⟨1,0⟩) := by
  have a : action g.linearPart g.offset flat = slope (g.linearPart.act ⟨1,0⟩) :=
    action_slope _ _ _ h
  generalize e : slope (g.linearPart.act ⟨1,0⟩) = S at a ⊢
  rw [← a]
  exact ⟨standard.marked g h,rechart_meridian g h⟩

theorem rational_cover (x : Raw.Expr) (b : x.box) {A : Set Ball} (r : Relative (slope x.vec) A) :
    ∃ C : TangleCover Solid A, Meridian C.port x.vec ∧ IsCoveringMapOn C.map Aᶜ := by
  let g : M.Marking := ⟨(read x b).val,⟨0,0⟩⟩
  have e : g.linearPart.act ⟨1,0⟩ = x.vec := read_vec x b
  have f := slope_cover g (read x b).unimodular
  rw [e] at f
  obtain ⟨C,c⟩ := f
  obtain ⟨D,l⟩ := C.relative r
  exact ⟨D,by rwa [l],D.closed⟩

theorem rational_word (x : Raw.Expr) (b : x.box) :
    ∃ C : TangleCover Solid (rational x b), Meridian C.port x.vec ∧
      IsCoveringMapOn C.map (rational x b)ᶜ :=
  rational_cover x b (rational_slope x b).symm

theorem Meridian.simple {d : V} {i : Torus → X} (h : Meridian i d)
    (b : IsEmbedding i) (k : V) :
    ∃ c : Angle → Torus, IsEmbedding c ∧ (∀ t : ℝ, c (phase t) = line d k t) ∧
      Set.range c = forget ⁻¹' Set.range (along d k) := by
  obtain ⟨E,w,e,_,f,_⟩ := h k
  let c (a : Angle) := line d k (Function.surjInv phase_quotient.surjective a)
  have g (t : ℝ) : E (rim (phase (t-w))) = i (line d k t) := by rw [f,sub_add_cancel]
  have z (t u : ℝ) : line d k t = line d k u ↔ phase t = phase u := by
    rw [← b.injective.eq_iff,← g,← g,e.injective.eq_iff,rim_injective.eq_iff]
    change phase t - phase w = phase u - phase w ↔ _
    exact sub_left_inj
  have v (t) : c (phase t) = line d k t :=
    (z _ _).mpr (Function.rightInverse_surjInv phase_quotient.surjective _)
  have a : Continuous c := by
    apply phase_quotient.isQuotientMap.continuous_iff.mpr
    rw [show c ∘ phase = line d k from funext v]
    exact wrap_quotient.continuous.comp
      (show Continuous (fun t : ℝ => (t*d.q+k.q,t*d.p+k.p)) by fun_prop)
  have j : Function.Injective c := by
    intro x y
    obtain ⟨t,rfl⟩ := phase_quotient.surjective x
    obtain ⟨u,rfl⟩ := phase_quotient.surjective y
    rw [v,v,z]
    exact id
  refine ⟨c,(a.isClosedEmbedding j).isEmbedding,v,?_⟩
  rw [bridge_preimage,← show c ∘ phase = line d k from funext v,
    Set.range_comp,Set.range_eq_univ.mpr phase_quotient.surjective,Set.image_univ]

theorem seam_line (d k t) :
    seam (line d k t) = line (d.dual.sign (-1)) (reflection.move k) t := by
  change lift reflection _ = _
  rw [lift_line]
  have e : reflection.linearPart.act d = d.dual.sign (-1) := by
    simp [reflection,M.act,V.sign,V.dual]
  rw [e]

theorem seam_pair (d e : V) :
    Jones.Arborescent.Boundary.det d (reflection.linearPart.act e) = d.pair e := by
  simp [Jones.Arborescent.Boundary.det,M.act,reflection,V.pair]

end Jones.Arborescent.Pillow.Geometry.Branched
