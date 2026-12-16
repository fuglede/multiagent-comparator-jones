import ArborescentTopology.TorusAction

/-!
# Tangle covers with marked torus boundary and changing the marking
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Branched

open Topology unitInterval Patch

open Ball
attribute [local instance] two_pos
attribute [local irreducible] pt act

/-- The torus over the outside sphere is parametrized, including
the locations of the four marks and the action of the involution. -/
structure TangleCover (X : Type) [TopologicalSpace X] (A : Set Ball) where
  map : X → Ball
  deck : X → X
  port : Torus → X
  branch : BranchMap map deck A
  embedding : IsEmbedding port
  over : ∀ t, map (port t) = pt 1 (forget t)
  equivariant : ∀ t, deck (port t) = port (-t)
  boundary : ∀ x, (∃ p, pt 1 p = map x) ↔ x ∈ Set.range port

def standard : TangleCover Solid flat :=
  ⟨solidMap,swap,wall,horizontal,wall_embedding,wall_fibre,swap_wall,wall_range⟩

def onBoundary (g : M.Marking) (h : g.linearPart.det = 1) : Boundary ≃ₜ Boundary where
  toFun := onSphere g
  invFun := onSphere (undoMark g)
  left_inv := congrFun (undone h)
  right_inv x := by
    change (onSphere g ∘ onSphere (undoMark g)) x = x
    rw [← affine_comp,compose_undo h]
    exact congrFun lin_one x
  continuous_toFun := affine_continuous _
  continuous_invFun := affine_continuous _

namespace TangleCover

variable {X : Type} [TopologicalSpace X] {A B : Set Ball} (C : TangleCover X A)

def change (f : Ball ≃ₜ Ball) (s : Boundary ≃ₜ Boundary) (g : Torus ≃ₜ Torus)
    (e : f '' A = B) (a : ∀ p, f (pt 1 p) = pt 1 (s p))
    (b : ∀ t, forget (g t) = s (forget t)) (d : ∀ t, g.symm (-t) = -g.symm t) :
    TangleCover X B where
  map := f ∘ C.map
  deck := C.deck
  port := C.port ∘ g.symm
  branch := e ▸ C.branch.transport f
  embedding := C.embedding.comp g.symm.isEmbedding
  over t := by
    simp only [Function.comp_apply,C.over,a,← b,Homeomorph.apply_symm_apply]
  equivariant t := by rw [Function.comp_apply,C.equivariant,Function.comp_apply,d]
  boundary x := by
    rw [Function.comp_apply,Set.range_comp,Set.range_eq_univ.mpr g.symm.surjective,
      Set.image_univ,← C.boundary]
    constructor
    · rintro ⟨p,h⟩
      obtain ⟨q,rfl⟩ := s.surjective p
      exact ⟨q,f.injective ((a q).trans h)⟩
    · rintro ⟨p,h⟩
      exact ⟨s p,(a p).symm.trans (congrArg f h)⟩

def marked (g : M.Marking) (h : g.linearPart.det = 1) :
    TangleCover X (action g.linearPart g.offset A) :=
  C.change (coneMap (onBoundary g h)) (onBoundary g h) (rechart g h)
    rfl (coneMap_pt _ 1) (lift_forget g) (lift_neg _)

def moved (H : Isotopy Ball) (e : H.atTime 1 '' A = B)
    (a : ∀ p, H.atTime 1 (pt 1 p) = pt 1 p) : TangleCover X B :=
  C.change (H.atTime 1) (.refl _) (.refl _) e a (fun _ => rfl) (fun _ => rfl)

theorem relative (h : Relative A B) : ∃ D : TangleCover X B, D.port = C.port := by
  obtain ⟨H,_,a,e⟩ := h
  exact ⟨C.moved H e (a 1),rfl⟩

theorem closed [CompactSpace X] [T2Space X] :
    IsCoveringMapOn C.map Aᶜ := C.branch.covering

end TangleCover

end Jones.Arborescent.Pillow.Geometry.Branched
