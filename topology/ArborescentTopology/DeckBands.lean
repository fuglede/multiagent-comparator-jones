import ArborescentTopology.AxisModels

/-!
# Equivariance of paired collars and their two local models
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Charts

open Topology Filter unitInterval Branched Patch SumBall

attribute [local instance] Branched.two_pos

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B}

def Symmetric (C : TangleCover X A) (F : Collar C.port) :=
  ∀ z, F.put (reflectBand z) = C.deck (F.put z)

structure Axial (C : TangleCover X A) : Prop where
  collar : ∃ F, Symmetric C F
  inside : ∀ x, x ∉ Set.range C.port → C.deck x = x → Axis C.deck x

theorem standard_axial : Axial standard := ⟨⟨modelCollar,band_reflect⟩,axis_solid⟩

namespace Interface

variable {J : Interface Z}

def Paired (J : Interface Z) := ∀ z, ∃ w, J.l w = -J.l z ∧ J.r w = -J.r z

theorem compatible (h : J.Paired) (z : Z) :
    J.bands.left (reflectBand (J.bands.l z)) = J.bands.right (reflectBand (J.bands.r z)) := by
  obtain ⟨w,a,b⟩ := h z
  exact J.bands.meet.mpr ⟨w,Prod.ext rfl a.symm,Prod.ext rfl b.symm⟩

def mirror (h : J.Paired) := J.bands.combine
  (f := J.bands.left ∘ reflectBand) (g := J.bands.right ∘ reflectBand) (compatible h)

theorem mirror_put (h : J.Paired) {F : Collar C.port} {G : Collar D.port}
    (a : Symmetric C F) (b : Symmetric D G)
    {τ : (J.sew C D).Space → (J.sew C D).Space}
    (l : ∀ x, τ ((J.sew C D).left x) = (J.sew C D).left (C.deck x))
    (r : ∀ x, τ ((J.sew C D).right x) = (J.sew C D).right (D.deck x))
    (u : J.bands.Space) :
    J.put F G (mirror h u) = τ (J.put F G u) := by
  rcases J.bands.sides u with ⟨x,rfl⟩|⟨x,rfl⟩
  · exact (congrArg (J.sew C D).left (a x)).trans (l _).symm
  exact (congrArg (J.sew C D).right (b x)).trans (r _).symm

end Interface

theorem annular_paired : annular.Paired :=
  fun z => ⟨reverseTube z,(belt_neg true z).symm,(belt_neg false z).symm⟩

theorem full_paired : full.Paired := fun t => ⟨-t,rfl,lift_neg _ _⟩

theorem pattern_mirror (u : AnnulusBand) :
    pattern (Interface.mirror annular_paired u) = swap (pattern u) := by
  rcases annular.bands.sides u with ⟨v,rfl⟩|⟨v,rfl⟩
  · exact (congrArg (part false) (band_reflect v)).trans (part_reflect _ _)
  exact (congrArg (part true) (band_reflect v)).trans (part_reflect _ _)

theorem mirror_outside :
    ∃ F : Collar outside, ∀ z, F.put (reflectBand z) = Interface.mirror annular_paired (F.put z) := by
  have n (t) : Set.range pattern ∈ 𝓝 (wall t) := by
    rw [← outside_eq t]
    exact pattern_near (exposed t).choose_spec.1
  obtain ⟨F,g,e⟩ := modelCollar.pull_param pattern_embedding outside_eq n
  exact ⟨F,fun z => pattern_embedding.injective (by
    rw [pattern_mirror,e,e]
    exact band_reflect (Prod.map g id z))⟩

theorem cylinder_mirror (u : full.bands.Space) :
    cylinder (Interface.mirror full_paired u) = turn (cylinder u) := by
  rcases full.bands.sides u with ⟨v,rfl⟩|⟨v,rfl⟩
  · rfl
  exact Prod.ext (lift_neg reflection v.2) rfl

end Jones.Arborescent.Pillow.Geometry.Charts
