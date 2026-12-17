import ArborescentTopology.ExteriorIndex

/-!
# Splicing given standard covers of arborescent tangles
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Alexander

open Topology Filter unitInterval Branched Periods

open Diagram Three Raw Raw.Laurent EvenFillings Jones.TL₂.SecondOrder

attribute [local instance] Branched.two_pos

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set Ball} {C : TangleCover X A} {D : TangleCover Y B} {d e : Diagram}

theorem port_profile {i : Torus → X} {j : Torus → Y} {x : V} (f : X ≃ₜ Y)
    (u : ∀ t, f (i t) = j t) (p : Profile j x) : Profile i x := by
  refine ⟨p.primitive,?_,?_⟩
  · intro G _ c h
    obtain ⟨a,t,k⟩ := p.restrict (h.pullback f.symm.continuous)
    refine ⟨a,?_,?_⟩
    · have l : pull (pull c f.symm) j = pull c i := by
        funext z w
        simp only [pull,← u,f.symm_apply_apply]
      unfold Traces at t
      rwa [l] at t
    intro b
    have l : pull (pull c f.symm) f = c := by
      funext z w
      simp only [pull,f.symm_apply_apply]
    rw [← l]
    exact (k b).pullback f.continuous
  intro G _ a
  obtain ⟨c,h,t⟩ := p.extend a
  refine ⟨_,h.pullback f.continuous,?_⟩
  have l : pull (pull c f) i = pull c j := by
    funext z w
    simp only [pull,u]
  unfold Traces
  rwa [l]

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

theorem exterior_profile (c : Charts.Axial C) (r : Ball.Relative A d.realize)
    (a : Primitive d.raw.vec) : Profile C.port d.raw.vec ∧ LocalExtension X := by
  obtain ⟨f,_,u⟩ := Comparison.relative c (Charts.diagram_axial d) r
  exact ⟨port_profile f u (diagram_profile d a),
    (diagram_extension d).retract f.symm.continuous f.continuous f.left_inv⟩

theorem exterior_splice (c : Charts.Axial C) (t : Charts.Axial D)
    (r : Ball.Relative A d.realize) (s : Ball.Relative B e.realize)
    (p : Primitive d.raw.vec) (q : Primitive e.raw.vec)
    (h : Det d.raw.col e.raw.col) :
    Spliced (filling C D) C D ∧
    ∀ {a b : Expr} {l m : ℝ}, Substitute d a → Substitute e b →
      HasCoefficient X l → HasCoefficient Y m → (defect d e a b : ℝ) = 288 * l * m := by
  obtain ⟨i,u⟩ := exterior_profile c r p
  obtain ⟨j,v⟩ := exterior_profile t s q
  have k := (d.raw.atVec.unit e.raw.atVec).mp h
  refine ⟨Periods.splice i u j v _ (by decide) (plain_identification _ _)
    (by simpa only [action_one] using k),?_⟩
  intro a b l m z w L R
  rw [L.unique (exterior_coefficient c r p),R.unique (exterior_coefficient t s q)]
  exact splice p q h z w

theorem presentation_splice {K : Set RoundThree} (P : Presentation K)
    (k : IsConnected K) (j : V.UnitVal (value P.coefficients))
    (c : Charts.Axial C) (t : Charts.Axial D)
    (r : Ball.Relative A P.left.realize) (s : Ball.Relative B P.right.realize) :
    Nonempty ((filling C D).Space ≃ₜ (Branched.closure P).Space) ∧
    Spliced (filling C D) C D ∧
    ∃ (l m : ℝ) (a b : Expr), HasCoefficient X l ∧ HasCoefficient Y m ∧
      Substitute P.left a ∧ Substitute P.right b ∧
      IsCircle (P.left.close (draw b)) ∧ IsCircle (P.right.close (draw a)) ∧
      V.UnitVal (value (P.left.polynomial (draw b))) ∧
      V.UnitVal (value (P.right.polynomial (draw a))) ∧
      ((curvature P.coefficients - curvature (P.left.polynomial (draw b)) -
        curvature (P.right.polynomial (draw a)) : ℤ) : ℝ) = 288 * l * m := by
  have i : Ambient (round '' numerator A B) (P.left.close P.right) :=
    (numerator_relative r s).transport round
  have h := (oriented_represents _ _ (P.single k)).det j
  obtain ⟨_,a,b,p,q,u,v,g⟩ := diagram_splice P k j
  exact ⟨Comparison.presented P (round_cover C D) (c.close t) (i.trans P.realizes.symm),
    (exterior_splice c t r s p q h).1,_,_,a,b,exterior_coefficient c r p,
    exterior_coefficient t s q,u,v,g⟩

end Jones.Arborescent.Pillow.Geometry.Alexander
