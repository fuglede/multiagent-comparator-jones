import ArborescentTopology.IdentityTransport

/-!
# Simple connectivity of the round three-sphere and the torus obstruction
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

open Three Ball Comparison

variable {G : Type} [Group G]

theorem ball_trivial {c : Cochain Ball G} (h : Flat c) : ∃ f, Primitive c f := by
  let f : C(I × Ball,Ball) := ⟨Comparison.shrink,by unfold Comparison.shrink times;fun_prop⟩
  have t := h.contract f ⟨((0,0),0),by norm_num [squares]⟩
    (fun y => Subtype.ext (by change times ((0:I):ℝ) y.val = _;simp [times]))
  have a : (fun y => f (1,y)) = id := by
    funext y
    exact Subtype.ext (by change times ((1:I):ℝ) y.val = _;simp [times])
  rw [a] at t
  exact t

theorem round_trivial {c : Cochain RoundThree G} (h : Flat c) : ∃ f, Primitive c f := by
  have : ConnectedSpace Boundary := projection.surjective.connectedSpace projection.continuous
  let e : hemispheres.Space ≃ₜ Model :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toModel
      ⟨model_embedding.injective,model_onto⟩) model_embedding.continuous
  let j := e.trans Three.round
  have t := h.pullback j.continuous
  obtain ⟨_,u⟩ := ball_trivial (t.pullback hemispheres.left_continuous)
  obtain ⟨_,v⟩ := ball_trivial (t.pullback hemispheres.right_continuous)
  obtain ⟨_,w⟩ := primitive_union hemispheres u v
  have a := w.pullback j.symm.continuous
  rw [show pull (pull c j) j.symm = c by funext x y;simp [pull]] at a
  exact ⟨_,a⟩

/-- The extension property can also be read from the standard cover of
the flat unknot. For simple connectivity we split the sphere into balls. -/
theorem round_simply_connected : SimplyConnectedSpace RoundThree := by
  have := Branched.two_pos
  let P : Diagram.Presentation (Extremal.closeCap Ball.flat) :=
    ⟨.horizontal,.vertical,Screen.ambient_refl _⟩
  obtain ⟨_,_,_,h,_,a⟩ := Charts.standard_cover P
  obtain ⟨e⟩ := sphere_of_unknot h a Trimming.empty
  have := (Periods.cover_local P).2.2
  have := e.surjective.pathConnectedSpace e.continuous
  have := e.compactSpace
  have l := (Periods.closure_extension P).retract e.continuous e.symm.continuous
    e.apply_symm_apply
  exact simply_connected l fun k => round_trivial k

variable {W : Type} [TopologicalSpace W]

def IncompressibleTorus (W : Type) [TopologicalSpace W] :=
  ∃ (i : Torus → W) (h : IsEmbedding i), Injects h.continuous

theorem IncompressibleTorus.transport {U : Type} [TopologicalSpace U]
    (k : IncompressibleTorus W) (e : W ≃ₜ U) : IncompressibleTorus U := by
  obtain ⟨i,h,r⟩ := k
  exact ⟨e ∘ i,e.isEmbedding.comp h,(homeo e).comp r⟩

theorem IncompressibleTorus.not_simply_connected (k : IncompressibleTorus W) :
    ¬ SimplyConnectedSpace W := by
  intro t
  obtain ⟨i,h,r⟩ := k
  have e : horizontal false ^ (1 : ℤ) * vertical false ^ (0 : ℤ) = 1 :=
    r _ (Subsingleton.elim _ _)
  exact one_ne_zero (torus_free false e).1

theorem IncompressibleTorus.not_sphere (k : IncompressibleTorus W) :
    IsEmpty (W ≃ₜ RoundThree) :=
  ⟨fun e => (k.transport e).not_simply_connected round_simply_connected⟩

end Jones.Arborescent.Pillow.Geometry.Holonomy
