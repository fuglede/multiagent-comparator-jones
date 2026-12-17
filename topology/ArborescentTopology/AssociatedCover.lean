import ArborescentTopology.SectionDouble

/-!
# Discrete coverings associated to arbitrary group actions
-/

noncomputable section

namespace Jones.Arborescent.Pillow.Geometry.Holonomy

open Topology Filter unitInterval Branched
open Periods (Route Cochain pull nearby Agree short_paths)

variable {X Y G S : Type} [TopologicalSpace X] [TopologicalSpace Y] [Group G]
    [MulAction G S] {c : Cochain X G} {f : X → G}

/-- The bundle associated to an arbitrary action on a discrete fibre. -/
structure Associated (S : Type) (c : Cochain X G) where
  base : X
  label : S

namespace Associated

def follow (p : Associated S c) (x : X) : Associated S c := ⟨x,c p.base x • p.label⟩

instance : TopologicalSpace (Associated S c) where
  IsOpen U := ∀ p ∈ U, ∀ᶠ x in 𝓝 p.base, p.follow x ∈ U
  isOpen_univ := fun _ _ => Eventually.of_forall fun _ => trivial
  isOpen_inter _ _ a b p h := (a p h.1).and (b p h.2)
  isOpen_sUnion S h := by
    rintro p ⟨U,u,g⟩
    exact (h U u p g).mono fun _ v => ⟨U,u,v⟩

theorem base_continuous : Continuous (base (S := S) (c := c)) := by
  apply continuous_def.mpr
  intro U a p b
  exact a.mem_nhds b

variable {U : Set X} {s : Y → Associated S c}

theorem patch_open (u : IsOpen U) (v : ∀ x ∈ U, PrimitiveAt c f x) (a : S) :
    IsOpen {p : Associated S c | p.base ∈ U ∧ (f p.base)⁻¹ • p.label = a} := by
  intro p h
  filter_upwards [u.mem_nhds h.1,v _ h.1] with x l r
  refine ⟨l,?_⟩
  change (f x)⁻¹ • (c p.base x • p.label) = a
  rw [← r,mul_inv_rev,mul_smul,inv_smul_smul,h.2]

theorem continuous (a : Continuous (base ∘ s)) (p : ∀ y, ∀ᶠ z in 𝓝 y,
    c (s y).base (s z).base • (s y).label = (s z).label) :
    Continuous s := by
  apply continuous_def.mpr
  intro S h
  apply isOpen_iff_mem_nhds.mpr
  intro y v
  have t := (a.continuousAt (x := y)).eventually (h (s y) v)
  filter_upwards [t,p y] with z d e
  have b : (s y).follow (s z).base = s z := by
    unfold follow
    rw [e]
  change s z ∈ S
  rw [← b]
  exact d

def coordinates [TopologicalSpace S] [DiscreteTopology S]
    (o : IsOpen U) (v : ∀ x ∈ U, PrimitiveAt c f x) :
    (base (S := S) (c := c) ⁻¹' U) ≃ₜ U × S where
  toFun p := (⟨p.val.base,p.prop⟩,(f p.val.base)⁻¹ • p.val.label)
  invFun z := ⟨⟨z.1,f z.1 • z.2⟩,z.1.prop⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv z := by simp
  continuous_toFun := by
    refine Continuous.prodMk ((base_continuous.comp continuous_subtype_val).subtype_mk _) ?_
    apply continuous_iff_continuousAt.mpr
    intro p
    have a := patch_open o v ((f p.val.base)⁻¹ • p.val.label)
    have t := (a.preimage continuous_subtype_val).mem_nhds (x := p) ⟨p.prop,rfl⟩
    refine (continuousAt_const (y := (f p.val.base)⁻¹ • p.val.label)).congr ?_
    filter_upwards [t] with q h
    exact h.2.symm
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Associated.continuous
    · exact continuous_subtype_val.comp continuous_fst
    intro z
    have t := (v z.1 z.1.prop).pullback
      (show ContinuousAt (fun w : U × S => w.1.val) z from
        (continuous_subtype_val.comp continuous_fst).continuousAt) rfl
    have a := ((isOpen_discrete {z.2}).preimage continuous_snd).mem_nhds (x := z) rfl
    filter_upwards [t,a] with w h e
    change w.2 = z.2 at e
    change c z.1 w.1 * f z.1 = f w.1 at h
    rw [e,← mul_smul,h]

theorem cover (S : Type) [MulAction G S] (h : Flat c) : IsCoveringMap (base (S := S) (c := c)) := by
  let : TopologicalSpace S := ⊥
  let := discreteTopology_bot S
  intro x
  obtain ⟨f,t⟩ := h x
  obtain ⟨U,u,o,b⟩ := mem_nhds_iff.mp t
  have v : ∀ z ∈ U, PrimitiveAt c f z := fun _ e => u e
  have a : IsEvenlyCovered (base (S := S) (c := c)) x S :=
    ⟨inferInstance,U,b,o,o.preimage base_continuous,coordinates o v,fun _ => rfl⟩
  exact a.to_isEvenlyCovered_preimage

end Associated

end Jones.Arborescent.Pillow.Geometry.Holonomy
