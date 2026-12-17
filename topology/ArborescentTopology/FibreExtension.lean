import ArborescentTopology.PartnerCap

/-!
# Extending a change of meridian coordinates over the filling with its core
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Direct

open Topology Filter unitInterval Branched SumBall Charts Periods Raw Diagram
open EvenFillings (draw_col draw_vec)

attribute [local instance] Branched.two_pos

open Patch
open Comparison (radialDisk radialDisk_continuous radialDisk_onto radialDisk_eq)

def cone (z : Band) : Solid := (radialDisk (z.1,z.2.1),z.2.2)

theorem cone_quotient : IsQuotientMap cone := by
  apply IsQuotientMap.of_surjective_continuous
  · rintro ⟨d,a⟩
    obtain ⟨⟨r,t⟩,rfl⟩ := radialDisk_onto d
    exact ⟨(r,t,a),rfl⟩
  exact (radialDisk_continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
    continuous_snd.snd

theorem cone_eq (r s : I) (z w : Torus) :
    cone (r,z) = cone (s,w) ↔ r = s ∧ (z = w ∨ s = 0 ∧ z.2 = w.2) := by
  rw [cone,cone,Prod.mk.injEq,radialDisk_eq]
  simp only [Prod.ext_iff]
  tauto

theorem cone_wall (t : Torus) : cone (1,t) = wall t :=
  Prod.ext (contract_one _) rfl

theorem cone_core (t : Torus) : cone (0,t) = core t.2 := by
  change (radialDisk (0,t.1),t.2) = (central,t.2)
  exact Prod.ext (Subtype.ext (by simp [radialDisk,contract,central])) rfl

theorem extend_fibre (g : Torus ≃ₜ Torus) (u : Angle ≃ₜ Angle)
    (h : ∀ t, (g t).2 = u t.2) :
    ∃ f : Solid ≃ₜ Solid, (∀ t, f (wall t) = wall (g t)) ∧ ∀ z, f (core z) = core (u z) := by
  let G := (Homeomorph.refl I).prodCongr g
  have e (x y : Band) : cone (G x) = cone (G y) ↔ cone x = cone y := by
    obtain ⟨r,z⟩ := x
    obtain ⟨s,w⟩ := y
    change cone (r,g z) = cone (s,g w) ↔ _
    rw [cone_eq,cone_eq,g.injective.eq_iff,h,h,u.injective.eq_iff]
  have v : Function.FactorsThrough (cone ∘ G) cone := fun _ _ j => (e _ _).mpr j
  let f := Function.extend cone (cone ∘ G) id
  have j (z : Band) : f (cone z) = cone (G z) := congrFun (v.extend_comp id) z
  have c : Continuous f := by
    apply cone_quotient.continuous_iff.mpr
    rw [show f ∘ cone = cone ∘ G from v.extend_comp id]
    exact cone_quotient.continuous.comp G.continuous
  have a : Function.Bijective f := by
    constructor
    · intro x y
      obtain ⟨z,rfl⟩ := cone_quotient.surjective x
      obtain ⟨w,rfl⟩ := cone_quotient.surjective y
      rw [j,j]
      exact (e z w).mp
    intro x
    obtain ⟨z,rfl⟩ := cone_quotient.surjective x
    obtain ⟨t,rfl⟩ := G.surjective z
    exact ⟨_,j t⟩
  refine ⟨(Equiv.ofBijective f a).toHomeomorphOfContinuousClosed c c.isClosedMap,?_,?_⟩
  · intro t
    change f (wall t) = _
    rw [← cone_wall,← cone_wall,j]
    rfl
  intro t
  change f (core t) = _
  rw [← show cone (0,(0,t)) = core t from cone_core _,j]
  exact (cone_core (g (0,t))).trans (congrArg core (h _))

/-- If the longitude coordinate of the attaching torus depends only
on the fibre, absorb all twisting into the solid torus. -/
theorem fibre_chart {X : Type} [TopologicalSpace X] {i j : Torus → X}
    {g : Torus ≃ₜ Torus} (E : Realization i g) (f : Torus ≃ₜ Torus)
    (a : ∀ t, i (f t) = j t) (u : Angle ≃ₜ Angle) (h : ∀ t, (g (f t)).2 = u t.2) :
    ∃ F : Realization j (Homeomorph.refl _), F.knot = E.knot := by
  obtain ⟨m,r,s⟩ := extend_fibre (f.trans g) u h
  refine E.change f m a (fun t => (r t).symm) (fun z => ⟨_,s z⟩) ?_
  intro t
  obtain ⟨z,rfl⟩ := u.surjective t
  exact ⟨_,s z⟩

end Jones.Arborescent.Pillow.Geometry.Direct
