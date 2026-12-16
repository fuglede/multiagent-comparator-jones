import ArborescentTopology.LiftImports
import ArborescentTopology.SheetSpace

/-!
# Evenly covered neighborhoods for the additive cocycle
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Periods

open Topology Filter unitInterval Branched

namespace Sheet

variable {X G : Type} [TopologicalSpace X] [AddCommGroup G]
variable {c : Cochain X G} {U : Set X} {f : X → G}

def coordinates [TopologicalSpace G] [DiscreteTopology G]
    (o : IsOpen U) (v : ∀ x ∈ U, PotentialAt c f x) :
    (base (c := c) ⁻¹' U) ≃ₜ U × G where
  toFun p := (⟨p.val.base,p.prop⟩,p.val.label - f p.val.base)
  invFun z := ⟨⟨z.1,f z.1 + z.2⟩,z.1.prop⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv z := by simp
  continuous_toFun := by
    refine Continuous.prodMk ((base_continuous.comp continuous_subtype_val).subtype_mk _) ?_
    apply continuous_iff_continuousAt.mpr
    intro p
    have a := patch_open o v (p.val.label - f p.val.base)
    have t := (a.preimage continuous_subtype_val).mem_nhds (x := p) ⟨p.prop,rfl⟩
    refine (continuousAt_const (y := p.val.label - f p.val.base)).congr ?_
    filter_upwards [t] with q h
    exact h.2.symm
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Sheet.continuous
    · exact continuous_subtype_val.comp continuous_fst
    intro z
    have t := (v z.1 z.1.prop).pullback
      (show ContinuousAt (fun w : U × G => w.1.val) z from
        (continuous_subtype_val.comp continuous_fst).continuousAt) rfl
    have a := ((isOpen_discrete {z.2}).preimage continuous_snd).mem_nhds (x := z) rfl
    filter_upwards [t,a] with w h e
    change c z.1 w.1 = (f w.1 + w.2) - (f z.1 + z.2)
    change w.2 = z.2 at e
    rw [e,add_sub_add_right_eq_sub]
    exact h

theorem cover (h : Closed c) : IsCoveringMap (base (c := c)) := by
  let : TopologicalSpace G := ⊥
  let := discreteTopology_bot G
  intro x
  obtain ⟨f,t⟩ := h x
  obtain ⟨U,u,o,b⟩ := mem_nhds_iff.mp t
  have v : ∀ z ∈ U, PotentialAt c f z := fun _ e => u e
  have a : IsEvenlyCovered (base (c := c)) x G :=
    ⟨inferInstance,U,b,o,o.preimage base_continuous,coordinates o v,fun _ => rfl⟩
  exact a.to_isEvenlyCovered_preimage

end Sheet

end Jones.Arborescent.Pillow.Geometry.Periods
